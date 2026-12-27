import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263909990440) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 1035930175722176566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336231399437) (lf 6124994649384040972300) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 828753601907441700) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 954868679756480523) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 1035951066443415628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 52232775721031) (lf 7453178241490100633620) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 999900283755282474) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 819211) (lf 1812111379) (lf 1812111379)) (node (lf 1573049) (lf 972859991139221526) (lf 1573049) (lf 1573049)) (node (lf 105784551419033653416149022) (lf 828750302432985110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 8191327255104513048646) (lf 3522871) (lf 3522871))) (node (node (lf 120409073885339) (lf 102258474139688) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644392003) (lf 7674584199774221926408) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526567) (lf 6125039693076896153626) (lf 131407143526567) (lf 131407143526567)) (lf 3539301))) (node (node (node (lf 1138823) (lf 136348502523944) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 6711590966) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 6125039685380314759180) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 891813892295540772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 79174300680324) (lf 1138764) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154468903) (lf 9150593983432754987092) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 7674584206371291693076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490073) (lf 7453340386469849055280) (lf 3490073) (lf 3490073))) (node (node (lf 5704491029) (lf 85767007567900) (lf 5704491029) (lf 5704491029)) (node (lf 104466155454618) (lf 7674476113383164837896) (lf 104466155454618) (lf 104466155454618)) (node (lf 1144036915530023070) (lf 7969732112650693017622) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3547567)) (node (node (lf 88521223397517) (lf 119852807847976) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 7453250292487068925960) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500738601) (lf 7453340374375221149722) (lf 66527500738601) (lf 66527500738601)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 116557292929078) (lf 1409392645) (lf 1409392645)) (node (lf 11074289796) (lf 17046683702) (lf 11074289796) (lf 11074289796)) (node (lf 15101206735) (lf 7969759128750899150860) (lf 15101206735) (lf 15101206735)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 1144030862041055243) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 8560081965106489327636) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227941) (lf 1044939579503476798) (lf 3227941) (lf 3227941))) (node (node (lf 47832447049751) (lf 102265050841116) (lf 47832447049751) (lf 47832447049751)) (node (lf 96114251522628260181950494) (lf 5903633718300100444168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1013431976446263456) (lf 7305703369191469744150) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178833)) (node (node (lf 4228112407) (lf 136347495727144) (lf 4228112407) (lf 4228112407)) (node (lf 14564335815) (lf 7969849198544423469064) (lf 14564335815) (lf 14564335815)) (node (lf 69826438291535) (lf 7453232291282698944544) (lf 69826438291535) (lf 69826438291535)) (lf 3383707))) (node (node (node (lf 1105927) (lf 102263910137914) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 119859653066816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1744981) (lf 5903633724897170210836) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7969849215037097885734) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 483379) (lf 16643981412) (lf 483379) (lf 483379)) (node (lf 6241820749) (lf 7969885233938512265236) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 1044953873154637912) (lf 3457325) (lf 3457325))) (node (node (lf 1261025489326342152) (lf 10469802012) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 175926223028256) (lf 7453178234893030866952) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603336999258325028) (lf 7969849206241004863510) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139)) (node (node (lf 2214830097) (lf 622636) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874766020804) (lf 6051198665889813790732) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 974931) (lf 1044936279357980704) (lf 974931) (lf 974931)) (lf 85771235721244)))) (node (node (node (node (lf 548869) (lf 5771689995) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1035933474257109046) (lf 2617548835) (lf 2617548835)) (node (lf 12249052440094493458444) (lf 7231799293808627335180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121147447) (lf 7969741127546529169444) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 15435874380) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 6272613642368306118676) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 7674755355251759988778) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 118759604838488) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 7969714098252183502870) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 8560262138778398425162) (lf 3522875) (lf 3522875))) (node (node (lf 8043618172539944263818) (lf 123151745204264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 6272640657369000624136) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7453223280784909303834) (lf 131407143297191) (lf 131407143297191)) (lf 3342697))) (node (node (node (lf 1204363) (lf 123151745122315) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1008926169741606966) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 6125057699778824273932) (lf 16040730831) (lf 16040730831)) (node (lf 136905775325369) (lf 999900283352629284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253969) (lf 981901276059746388) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 6494001592850987663380) (lf 15101272277) (lf 15101272277)) (node (lf 3244315) (lf 7674755358550294872112) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 85768618180636) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 5682263782215928414216) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7231871356900223533078) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 87971467575444) (lf 139646433067048) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630687948871) (lf 7453277314084833198088) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311464) (lf 8560199061995336056858) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3506553))) (node (node (node (lf 4630683653) (lf 119855827861558) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 12482953274) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839167571) (lf 909828289194442764) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388959) (lf 7969786164642314584102) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433759) (lf 123154362794070) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 14630551642) (lf 35737416572945) (lf 35737416572945)) (node (lf 122060489244874) (lf 909828289731313684) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711))) (node (node (lf 10134634630) (lf 1008892084881031196) (lf 10134634630) (lf 10134634630)) (node (lf 140200686117039) (lf 6493929528659879837704) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 8191147084731138834454) (lf 1859683) (lf 1859683)) (lf 3293521)) (node (node (lf 10805829783) (lf 16643981352) (lf 10805829783) (lf 10805829783)) (node (lf 14564253833) (lf 8191246156226359771144) (lf 14564253833) (lf 14564253833)) (node (lf 13503584176538181550126) (lf 7231916398394055458848) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327))) (node (node (node (lf 581639) (lf 102263641784378) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 126456722931776) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544200349672429731860) (lf 6493929535256949604372) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 1117012563415990362) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 7969903248337021779988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 7453367415764194721854) (lf 3211569) (lf 3211569))) (node (node (lf 1261056276323008520) (lf 3624239144) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691323553) (lf 828750301493461000) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 7453376400973216923670) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 6510092321) (lf 704556) (lf 6510092321) (lf 6510092321)) (node (lf 1044953874766020744) (lf 828743704692031500) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007667) (lf 7969885240535582031904) (lf 1007667) (lf 1007667)) (lf 85771235803164)))) (node (node (node (node (lf 286739) (lf 9060515880) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 6711509046) (lf 3422871587) (lf 3422871587)) (node (lf 5436465223) (lf 8559964867118130970636) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7969759141945038684196) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217707533) (lf 116557561364556) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068262641749675245580) (lf 1008922871206690900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511405016791359471638) (lf 7453205263087864905748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 8781559999676346351658) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 5682227753418909384712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 6125057705276382412822) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 8781695136252470034526) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 136347495350312) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 7305658325498614562824) (lf 55530505150531) (lf 55530505150531)) (node (lf 8781695141208057757862) (lf 7010528444612839030810) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391))) (node (node (node (lf 1597587) (lf 126453166161964) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 15033172022) (lf 6778331173) (lf 6778331173)) (node (lf 14966972615) (lf 7969732107153134878732) (lf 14966972615) (lf 14966972615)) (node (lf 136905708208312) (lf 7969885242734605287460) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 81605370723245044590002182) (lf 1008922871206674443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 14630469718) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 8191102047635353419796) (lf 136354476007636) (lf 136354476007636)) (node (lf 3391773) (lf 8781560002974881234992) (lf 3391773) (lf 3391773))) (node (node (lf 116558702747794) (lf 981870486713892892) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356211743) (lf 6493920521460625080328) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517664) (lf 7969741119849947774998) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293511)) (node (node (lf 1302559) (lf 6711590952) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 891813890416492552) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1958059) (lf 6493992592248802672672) (lf 1958059) (lf 1958059)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 9060515894) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 12483067962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151171) (lf 7453340366678639755276) (lf 5839151171) (lf 5839151171)) (node (lf 140204243271902) (lf 891813892429758502) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187857) (lf 126452897726550) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 139652607492186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999919527894007962) (lf 1044936278552674324) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522857) (lf 1044943977549987910) (lf 3522857) (lf 3522857))) (node (node (lf 5972877333) (lf 116558702215196) (lf 5972877333) (lf 5972877333)) (node (lf 864796144299262110) (lf 7453160220494521352200) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024035) (lf 909828289865531414) (lf 6913024035) (lf 6913024035)) (lf 3490133)) (node (node (lf 12819095707) (lf 6711328812) (lf 12819095707) (lf 12819095707)) (node (lf 14027366537) (lf 8781559980984648679432) (lf 14027366537) (lf 14027366537)) (node (lf 16040911023) (lf 7969786161343779700768) (lf 16040911023) (lf 16040911023)) (lf 136348502523915))) (node (node (node (lf 1630343) (lf 1008908580441292858) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 981901273039798348) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311307530437) (lf 7453160227091591118868) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 7969930279830390702118) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 123152013983755) (lf 11879456905) (lf 11879456905)) (node (lf 20669939732) (lf 765688910721662988) (lf 20669939732) (lf 20669939732)) (node (lf 69825498701911) (lf 7969930269934786052116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 7674755366246876266558) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 116553870049320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624206496) (lf 7969714090555602108424) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563847118798886) (lf 7969903249436533407766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 123708011454623) (lf 819244) (lf 123708011454623) (lf 123708011454623)) (node (lf 12175202411205714526218) (lf 7453151215494289850380) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13651140118577370775602) (lf 8560199065293870940192) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 10469212171)))) (node (node (node (node (lf 1138821) (lf 327687) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 116554004594742) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 828747003226963980) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7453277329477995986980) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017446539126980612) (lf 123151745384459) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8265123246295321624660) (lf 3288719403) (lf 3288719403)) (node (lf 5973401685) (lf 6493992585651732906004) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 936849889374634032) (lf 3227927) (lf 3227927))) (node (node (lf 7748434236364146507923) (lf 1144050653854679160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 6272523563778688778248) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 7231862349700968775702) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408193)) (node (node (lf 10478164982626875817996) (lf 1008911876090232872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940565910645915652) (lf 8191102041038283653128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 7453277323980437848090) (lf 1908841) (lf 1908841)) (lf 3359091))) (node (node (node (lf 872488965) (lf 102263641554998) (lf 872488965) (lf 872488965)) (node (lf 11074289796) (lf 139646433263670) (lf 11074289796) (lf 11074289796)) (node (lf 12396644407632502292496) (lf 7453232280287582666764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007707) (lf 8560226089090658467876) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 14227767307) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1144037459110920278) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7674611227969055965204) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 909831590682116158) (lf 3178785) (lf 3178785))) (node (node (lf 5838659603) (lf 954848888547098652) (lf 5838659603) (lf 5838659603)) (node (lf 69823216672815) (lf 7969660047360073564168) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 7305676347593705472022) (lf 123710025179297) (lf 123710025179297)) (lf 3244363)) (node (node (lf 6375612447) (lf 123152013983784) (lf 6375612447) (lf 6375612447)) (node (lf 14027382981) (lf 999900281473581064) (lf 14027382981) (lf 14027382981)) (node (lf 16040681643) (lf 8191093047033168429088) (lf 16040681643) (lf 16040681643)) (lf 3473789))) (node (node (node (lf 13221601413) (lf 442379) (lf 13221601413) (lf 13221601413)) (node (lf 95668720124038) (lf 12885524544) (lf 95668720124038) (lf 95668720124038)) (node (lf 14295916691) (lf 7969903243938975268876) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 136348502523990) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 126458870415456) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869853) (lf 7453367392674450538516) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 972891881070067792) (lf 3260715) (lf 3260715))) (node (node (lf 2214764553) (lf 9371927859933582409756) (lf 2214764553) (lf 2214764553)) (node (lf 1144019321196232862) (lf 8781325793804024987656) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 1044936278686892054) (lf 57731139018789) (lf 57731139018789)) (lf 3539287)) (node (node (lf 14966841503) (lf 1144016568389681196) (lf 14966841503) (lf 14966841503)) (node (lf 15638143185) (lf 8781650052977196253192) (lf 15638143185) (lf 15638143185)) (node (lf 140203773452463) (lf 909828290536620064) (lf 140203773452463) (lf 140203773452463)) (lf 85770967105564))) (node (node (node (lf 9740061023700435124228) (lf 12483387450) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 136347495612492) (lf 1400875) (lf 1400875)) (node (lf 118761551708308) (lf 6051225691885624573972) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260681) (lf 8781650069469870669862) (lf 3260681) (lf 3260681))) (node (node (lf 14027202705) (lf 15033171979) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 693635714730115092) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451415) (lf 7453178242589612261398) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 7969903274725300846660) (lf 3522869) (lf 3522869))) (node (node (lf 102815008792731) (lf 126450682658856) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 6493992579054663139336) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 7969930271034297679894) (lf 131407277777063) (lf 131407277777063)) (lf 3391845)) (node (node (lf 123708011454609) (lf 16643981356) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 8559955859918876213260) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 8191327234213792120864) (lf 1859795) (lf 1859795)) (lf 1144000076588236828))))) (node (node (node (node (node (lf 90117) (lf 105562176487464) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 12482723894) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 51132727140421) (lf 6272568601973985820684) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523817079) (lf 7305658340891777351716) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 105562176667712) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 15033172044) (lf 12550791339) (lf 12550791339)) (node (lf 52232775720983) (lf 7969687075554907602964) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 1138788) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 792723702625468452) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 7010483406417541988374) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 8560289158177139441734) (lf 3359035) (lf 3359035))) (node (node (lf 120409073901723) (lf 5100716072) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 7969732104954111623176) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 6272613645666841002010) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1204359) (lf 139647037456424) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 126450683002934) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 6272613637970259607564) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 909828290805055524) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771571798154) (lf 139647037456460) (lf 85771571798154) (lf 85771571798154)) (node (lf 4228243499) (lf 14227898452) (lf 4228243499) (lf 4228243499)) (node (lf 6510288981) (lf 7969732111551181389844) (lf 6510288981) (lf 6510288981)) (node (lf 3522841) (lf 7453367408067613327408) (lf 3522841) (lf 3522841))) (node (node (lf 172037) (lf 954848888546983964) (lf 172037) (lf 172037)) (node (lf 104466155389082) (lf 7969624018563054534664) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 86322065875085) (lf 123151745384488) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7969759126551875895304) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 7453376403172240179226) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 116557561364534) (lf 2483134469) (lf 2483134469)) (node (lf 1351812) (lf 8486367067296275890234) (lf 1351812) (lf 1351812)) (node (lf 15101206673) (lf 8781415867995595816972) (lf 15101206673) (lf 15101206673)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 1144030862913814612) (lf 1302663) (lf 1302663)) (node (lf 26941189365801) (lf 17046683734) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610245066955) (lf 855785094202769428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 909834889216999492) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 7822284264148849655836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 6051207670890045292552) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062240) (lf 7453277321781414592534) (lf 123709958062240) (lf 123709958062240)) (lf 3211601)) (node (node (lf 6375596055) (lf 139646433263656) (lf 6375596055) (lf 6375596055)) (node (lf 15638077639) (lf 7453367386077380771848) (lf 15638077639) (lf 15638077639)) (node (lf 1648386740300070958) (lf 7969741125347505913888) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3408255))) (node (node (node (lf 73735) (lf 954865384644313146) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 8486511185782886891584) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133264076821) (lf 6051207677487115059220) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260675) (lf 7453367402570055188518) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 1035947770123173978) (lf 5436088337) (lf 5436088337)) (node (lf 417811) (lf 17046683748) (lf 417811) (lf 417811)) (node (lf 6241820701) (lf 8191246162823429537812) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 1071975470918910040) (lf 3506477) (lf 3506477))) (node (node (lf 1261056276323024916) (lf 126454307012636) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 175926222913568) (lf 7969687068957837836296) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603338648727093284) (lf 8191210135125922136086) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162463)) (node (node (lf 4362346525) (lf 116554944118828) (lf 4362346525) (lf 4362346525)) (node (lf 972891882010476680) (lf 6124985642184786214924) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899)) (lf 954848891969896476)))) (node (node (node (node (lf 155659) (lf 9328836648) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 12885426230) (lf 2885984291) (lf 2885984291)) (node (lf 12249052438445024641036) (lf 7305586270103599759372) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523800663) (lf 8191102056431446442020) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 1116998269764829248) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 16643981388) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 6493974571253223391252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7969903260431649685546) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1117019160485757030) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 127555697860712) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 8191075027137100775446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162431) (lf 8560262142076933308496) (lf 3162431) (lf 3162431))) (node (node (lf 8043618172539877081226) (lf 6711328808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 6494001586253917896712) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 828753601236353050) (lf 135805189808295) (lf 135805189808295)) (lf 3162479))) (node (node (node (lf 1335435) (lf 123154631229484) (lf 1335435) (lf 1335435)) (node (lf 6778298403) (lf 119853479051318) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 6272631652368769122316) (lf 13893198023) (lf 13893198023)) (node (lf 136904835801273) (lf 1044936279626416164) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 385055) (lf 981901273039798283) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 828753600833699860) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277083) (lf 7969903263730184568880) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 10469310492) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 5903624711100845686792) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 7305658333195195957270) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 87971467575436) (lf 116554944118824) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027664488512300269574) (lf 7969786148149640167432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 8781559990880253329434) (lf 16712016103) (lf 16712016103)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 119856096297014) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 1144016568389910586) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 936849886958714892) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 8560081975002093977638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695903) (lf 123154631229526) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 1144034160576069722) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060489244826) (lf 936849887495585812) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863))) (node (node (lf 10604437638) (lf 1116978477548535836) (lf 10604437638) (lf 10604437638)) (node (lf 140200686117023) (lf 828744803935240200) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 8560081966206000955414) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 12819112095) (lf 17046683688) (lf 12819112095) (lf 12819112095)) (node (lf 15637995657) (lf 7674755336560062316552) (lf 15637995657) (lf 15637995657)) (node (lf 13503584176538181550126) (lf 7305703374689027883040) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060024331))) (node (node (node (lf 1122439) (lf 102263910219834) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 9371981922920320254016) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544182333624451366932) (lf 828744804740546580) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3449251) (lf 7674755353052736733222) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 1144034161180262490) (lf 11879456909) (lf 11879456909)) (node (lf 102266595197074) (lf 675614719150833672) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690034767) (lf 8191264177221939052564) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 7453376422963449479230) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 102258474057768) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 7010483398720960593928) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 7674737329858134196246) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 87046201075363972919820304) (lf 14630469676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044953874766004360) (lf 7010429357724455305228) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 811091) (lf 7674755349754201849888) (lf 811091) (lf 811091)) (lf 981870490002604060)))) (node (node (node (node (lf 548899) (lf 9328951336) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 126450682921014) (lf 6644097059) (lf 6644097059)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 8191120070829955956772) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 9328836684) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 116554944135252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 5903588682303826657288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 6272631657866327261206) (lf 140202699612367) (lf 140202699612367)) (lf 3309887)) (node (node (lf 15944730714125) (lf 139646432886824) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 7453232278088559411208) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 7453250302382673575962) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309935))) (node (node (node (lf 1597603) (lf 1105964) (lf 1597603) (lf 1597603)) (node (lf 6778363941) (lf 1144037459110920246) (lf 6778363941) (lf 6778363941)) (node (lf 16040714439) (lf 8560027917512914272268) (lf 16040714439) (lf 16040714439)) (node (lf 1121531562716496056) (lf 8191246171619522560036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 123152013983830) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 8560036929110215540756) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 7969930285327948841008) (lf 3440925) (lf 3440925))) (node (node (lf 116558232961156) (lf 85768618213404) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 828743704423596040) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738332016672) (lf 8191102048734865047574) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342663)) (node (node (lf 2214846491) (lf 704552) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 909828288926007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859787) (lf 828752502127362080) (lf 1859787) (lf 1859787)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 126452897726518) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 9371981919621785370682) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839151123) (lf 7453367388276404027404) (lf 5839151123) (lf 5839151123)) (node (lf 140204243271870) (lf 909828290939273254) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1140957193) (lf 126453166162006) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 1035951066443448416) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321755) (lf 1071957876316946452) (lf 6510321755) (lf 6510321755)) (node (lf 3162411) (lf 1071965575314260038) (lf 3162411) (lf 3162411))) (node (node (lf 2214780937) (lf 1008892084881113116) (lf 2214780937) (lf 2214780937)) (node (lf 1144019871287689390) (lf 7969669054559328321544) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 13060754226330580041762) (lf 936849887629803542) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3539285)) (node (node (lf 14966579355) (lf 442412) (lf 14966579355) (lf 14966579355)) (node (lf 15638143173) (lf 8560226073697495678984) (lf 15638143173) (lf 15638143173)) (node (lf 17114718415) (lf 8560081971703559094304) (lf 17114718415) (lf 17114718415)) (lf 85771235426332))) (node (node (node (lf 1122313) (lf 1035930177937129530) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1008922871206674508) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 7969669061156398088212) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761))) (node (node (lf 14026940553) (lf 123154631262304) (lf 14026940553) (lf 14026940553)) (node (lf 169328146415636) (lf 792710508485935116) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690001951) (lf 8191327227616722354196) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 7969903271426765963326) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897477251082) (lf 119852807585832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 869299194036617376) (lf 8191075019440519381000) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608643271) (lf 8191264178321450680342) (lf 128108608643271) (lf 128108608643271)) (lf 3514795)) (node (node (lf 106113677893777) (lf 136347495727148) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175256455500821782538) (lf 7674512144379207122956) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023651) (lf 8781559994178788212768) (lf 2023651) (lf 2023651)) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 1105960) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 116554944118838) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 7010456379322219577356) (lf 7449731147) (lf 7449731147)) (node (lf 139654621749478) (lf 7969786163542802956324) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 81000834017453136398098442) (lf 123154631229516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 981901273710936148) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 828752501322055700) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 972878686393663536) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 1144050654123114616) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 7231754255613330292744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479582) (lf 7305649325995941199894) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 105559827677224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565911115702276) (lf 8560036922513145774088) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66527500755045) (lf 909828290133966874) (lf 66527500755045) (lf 66527500755045)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 102263909990454) (lf 1409359877) (lf 1409359877)) (node (lf 1351842) (lf 15435874358) (lf 1351842) (lf 1351842)) (node (lf 1513254010252525584) (lf 8560036924712169029644) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1007675) (lf 8191327236412815376420) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 14228217940) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 819286) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961290) (lf 828759098391920660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553))) (node (node (lf 3691241495) (lf 1008892084880850972) (lf 3691241495) (lf 3691241495)) (node (lf 96111964126363120197550110) (lf 8191020976244990836744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 7453250300183650320406) (lf 123710025113761) (lf 123710025113761)) (lf 3342667)) (node (node (lf 2080595991) (lf 15033172008) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 1044936277747367944) (lf 14564253893) (lf 14564253893)) (node (lf 15235375275) (lf 8560027928508030550048) (lf 15235375275) (lf 15235375275)) (lf 3506557))) (node (node (node (lf 11074183301) (lf 1138742) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 8191264172823892541452) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 139647037456470) (lf 2214731785) (lf 2214731785)) (node (lf 12886352016) (lf 136354475212896) (lf 12886352016) (lf 12886352016)) (node (lf 6510321749) (lf 7674728321559367811092) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 999913478834339920) (lf 3309867) (lf 3309867))) (node (node (lf 5972959253) (lf 8486511165991677591580) (lf 5972959253) (lf 5972959253)) (node (lf 1581121) (lf 5903651732698609958920) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 1071957876451164182) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359067)) (node (node (lf 8191210140627843104918) (lf 105559827677228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564335753) (lf 5534689831825006821388) (lf 14564335753) (lf 14564335753)) (node (lf 1144045712428351662) (lf 936849888300892192) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85771235541020))) (node (node (node (lf 79174032212100) (lf 1116994971229945914) (lf 79174032212100) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 1008926169741606988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112082825364) (lf 6125012668180596998164) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293449) (lf 7453277332776530870314) (lf 3293449) (lf 3293449))) (node (node (lf 7674638256168252833928) (lf 15033524320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 720657312494387220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 7969687076654419230742) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 8560199085085080240196) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 360488) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 828752500516749320) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 8191327228716233981974) (lf 135805324288167) (lf 135805324288167)) (lf 3424613)) (node (node (lf 864779649745649808) (lf 17046683692) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982089117834) (lf 8781316788803793485836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 8560262115688654241824) (lf 1859763) (lf 1859763)) (lf 9060057128))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 155653) (lf 155653)) (node (lf 1008911880453062800) (lf 1144016568389681206) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388872717) (lf 6493929530858903093260) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7453232293481722200100) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 1035933476472012864) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 1117015860944044108) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 6051252713483388846100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7453367404769078444074) (lf 3260685) (lf 3260685))) (node (node (lf 5570256915) (lf 15436144742) (lf 5570256915) (lf 5570256915)) (node (lf 16644571321) (lf 101166076616740) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 7305631311597431685142) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 8781650087062056714310) (lf 3391803) (lf 3391803))) (node (node (lf 6862900449933387776138) (lf 5771804712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 8191093033839028895752) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 7453205266386399789082) (lf 135805726941383) (lf 135805726941383)) (lf 3228009))) (node (node (node (lf 1335431) (lf 9328836652) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 704566) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 6493974566855176880140) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456473) (lf 936849888569327652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771370446980) (lf 116557292945492) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 8191093040436098662420) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 7453376415266868084784) (lf 3162395) (lf 3162395))) (node (node (lf 696341) (lf 981870486713860124) (lf 696341) (lf 696341)) (node (lf 102816283967642) (lf 8559919828922833928200) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690051161) (lf 6494001593950499291158) (lf 53332690051161) (lf 53332690051161)) (lf 3195205)) (node (node (lf 88521223348365) (lf 6711509032) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151012419) (lf 828759097586614280) (lf 56630151012419) (lf 56630151012419)) (node (lf 1621353597059760168) (lf 7674755346455666966554) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 9060401206) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8486457139288823463994) (lf 1368103) (lf 1368103)) (node (lf 123159329751184) (lf 7453277316283856453644) (lf 123159329751184) (lf 123159329751184)) (node (lf 14093884496544902529118) (lf 7305703377987562766374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 119855827861590) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 1008926170010091610) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066907) (lf 882806691967041556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 936856486981271620) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 864776896133988380) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 6124994647185017716744) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709957996704) (lf 7674638250666331865110) (lf 123709957996704) (lf 123709957996704)) (lf 3244369)) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 7674728314962298044424) (lf 14027382921) (lf 14027382921)) (node (lf 1648378493358686254) (lf 8560036935707285307424) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3441023))) (node (node (node (lf 188423) (lf 954865381221548043) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 6124994653782087483412) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 7453376409769309945894) (lf 3293443) (lf 3293443))) (node (node (lf 5436219409) (lf 14630469643) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 8560181044298291658772) (lf 6241755165) (lf 6241755165)) (node (lf 3522861) (lf 1044957171689521246) (lf 3522861) (lf 3522861))) (node (node (lf 1261056275651919880) (lf 136349911810076) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691389105) (lf 6051252706886319079432) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7453367393773962166294) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 6509830173) (lf 6711590956) (lf 6509830173) (lf 6509830173)) (node (lf 1044949476048404616) (lf 6272559594774731063308) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1007715) (lf 7969849211738563002400) (lf 1007715) (lf 1007715)) (lf 954848892238331932)))) (node (node (node (node (lf 286731) (lf 119855827861544) (lf 286731) (lf 286731)) (node (lf 6644080675) (lf 119852807847990) (lf 6644080675) (lf 6644080675)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 8560036937906308562980) (lf 8523800631) (lf 8523800631))) (node (node (lf 1663115) (lf 1144019867529101376) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1144050653250650188) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 828750302298767380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 8191264189316566958122) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1144040758250029158) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 8560009908611962896406) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211583) (lf 8560289163674697580624) (lf 3211583) (lf 3211583))) (node (node (lf 1286173) (lf 126450682740776) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 828753600028393480) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 7453232287984164061210) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244399))) (node (node (node (lf 1597579) (lf 9060515884) (lf 1597579) (lf 1597579)) (node (lf 3020234789) (lf 14630469686) (lf 3020234789) (lf 3020234789)) (node (lf 14966972619) (lf 828752500785184780) (lf 14966972619) (lf 14966972619)) (node (lf 136905708339416) (lf 1071957877390688292) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 647199) (lf 981901276328181844) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 9372062998708729348180) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 7453232284685629177876) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 8191264192615101841456) (lf 3293467) (lf 3293467))) (node (node (lf 85771907383428) (lf 85767007600668) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 6051198663690790535176) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 7453232285785140805654) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 86321998758028) (lf 14227767336) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736546106338197510) (lf 8560081958509419560968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16644907238) (lf 8191327230915257237530) (lf 16644907238) (lf 16644907238)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 123154362794038) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 9371927876426256826426) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 972878683977744396) (lf 5704933443) (lf 5704933443)) (node (lf 140204310257855) (lf 855785095410728998) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695919) (lf 9060515926) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 126458467762266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489179290) (lf 972878684514615316) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 972886383511928902) (lf 3326247) (lf 3326247))) (node (node (lf 2214780949) (lf 954848889621086236) (lf 2214780949) (lf 2214780949)) (node (lf 140200551866543) (lf 7010438362724686807048) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806307) (lf 855785094336987158) (lf 6778806307) (lf 6778806307)) (lf 3375445)) (node (node (lf 14966595743) (lf 105557411676204) (lf 14966595743) (lf 14966595743)) (node (lf 14564335813) (lf 7969903241739952013320) (lf 14564335813) (lf 14564335813)) (node (lf 17114718439) (lf 7453277327278972731424) (lf 17114718439) (lf 17114718439)) (lf 9060319243))) (node (node (node (lf 1237127) (lf 981886982408585274) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 136352327729216) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544200348022960848916) (lf 7010438369321756573716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3514795) (lf 7969903258232626429990) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 1144034161448697946) (lf 14026940557) (lf 14026940557)) (node (lf 3422855189) (lf 666609718919331852) (lf 3422855189) (lf 3422855189)) (node (lf 69825498701915) (lf 8560199058696801173524) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7969885257028256448574) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 105557411594280) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 7305631303900850290696) (lf 106115624272048) (lf 106115624272048)) (node (lf 56631493189671) (lf 7969885235038023893014) (lf 56631493189671) (lf 56631493189671)) (lf 3408225)) (node (node (lf 106113677910173) (lf 123152013983788) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7969903254934091546656) (lf 811059) (lf 811059)) (lf 85771235917852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 622646) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 6125012663782550487052) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 828759099465662500) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 119855827861580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 14227783764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53332287348821) (lf 8560009907512451268628) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 891813893100847152) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 6051162634893771505672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 6493992586751244533782) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 18143888187405) (lf 102261292744744) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 7674593206973476683784) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 7674611231267590848538) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 360459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778298373) (lf 126450683117622) (lf 6778298373) (lf 6778298373)) (node (lf 16040845519) (lf 6272640659568023879692) (lf 16040845519) (lf 16040845519)) (node (lf 136904768684216) (lf 7674755351953225105444) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 15033172054) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189259) (lf 828755799856988180) (lf 52233044189259) (lf 52233044189259)) (node (lf 3490077) (lf 8191327243009885143088) (lf 3490077) (lf 3490077))) (node (node (lf 116558702747780) (lf 864776894657511452) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823216705591) (lf 7010429355525432049672) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944727638820388896) (lf 8560036930209727168534) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162443)) (node (node (lf 2214846487) (lf 1008926169741606952) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 936849886690279432) (lf 15503843527) (lf 15503843527)) (node (lf 1663147) (lf 7453223284083444187168) (lf 1663147) (lf 1663147)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 126453166161974) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 136351925076026) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698586323) (lf 7453376395475658784780) (lf 14698586323) (lf 14698586323)) (node (lf 140204243140798) (lf 936849888703545382) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214731789) (lf 1106006) (lf 2214731789) (lf 2214731789)) (node (lf 12886352046) (lf 15033204832) (lf 12886352046) (lf 12886352046)) (node (lf 6241869909) (lf 7453340371076686266388) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 936859785516154954) (lf 3195179) (lf 3195179))) (node (node (lf 5972959255) (lf 10469687324) (lf 5972959255) (lf 5972959255)) (node (lf 1144019871287689374) (lf 8191029983444245594120) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892579) (lf 972878684648833046) (lf 1892579) (lf 1892579)) (lf 3359063)) (node (node (lf 12819095703) (lf 136347495350316) (lf 12819095703) (lf 12819095703)) (node (lf 14564237449) (lf 8191327221019652587528) (lf 14564237449) (lf 14564237449)) (node (lf 17114718383) (lf 855785095008075808) (lf 17114718383) (lf 17114718383)) (lf 85770967023644))) (node (node (node (lf 2751537157) (lf 12483354682) (lf 2751537157) (lf 2751537157)) (node (lf 57727649128457) (lf 14227767372) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307415701) (lf 8191029990041315360788) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 8191327237512327004198) (lf 3211529) (lf 3211529))) (node (node (lf 11879587985) (lf 1035951068658057312) (lf 11879587985) (lf 11879587985)) (node (lf 20669825044) (lf 909804098797781004) (lf 20669825044) (lf 20669825044)) (node (lf 69825498701855) (lf 8560289130689348747284) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 8191327250706466537534) (lf 3473717) (lf 3473717))) (node (node (lf 85232590957989897410068490) (lf 123151745122344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115221553312) (lf 8560009900915381501960) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608643239) (lf 8560199059796312801302) (lf 128108608643239) (lf 128108608643239)) (lf 3195235)) (node (node (lf 123705863938193) (lf 139646433263660) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500754599946) (lf 7969660049559096819724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 7969930276531855818784) (lf 2023635) (lf 2023635)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335429) (lf 327691) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 14227767350) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 7453178237092054122508) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 8560081973902582349860) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 126453166161996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 7305649324896429572116) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 999900284157935664) (lf 3293463) (lf 3293463))) (node (node (lf 1946329107) (lf 85764860084252) (lf 1946329107) (lf 1946329107)) (node (lf 102816351084699) (lf 7305541231908302716936) (lf 102816351084699) (lf 102816351084699)) (node (lf 9371954918371161129118) (lf 7453223278585886048278) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473729)) (node (node (lf 10478164982626875768844) (lf 12885426216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14295802051) (lf 8781397851398063046664) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498665) (lf 972878684917268506) (lf 57731273498665) (lf 57731273498665)) (lf 3506547))) (node (node (node (lf 2483101701) (lf 105562176487478) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 1144040757645852726) (lf 11074289796) (lf 11074289796)) (node (lf 1513262256791076880) (lf 7305676342096147333132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007709) (lf 8560289139485441769508) (lf 1007709) (lf 1007709))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 139646433263702) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 7453277320681902964756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277089) (lf 972881985465417790) (lf 3277089) (lf 3277089))) (node (node (lf 5838725143) (lf 85768618295324) (lf 5838725143) (lf 5838725143)) (node (lf 96114251527134608856825886) (lf 8559955857719852957704) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709622460577) (lf 828759098526138390) (lf 123709622460577) (lf 123709622460577)) (lf 3457357)) (node (node (lf 4228112411) (lf 126450683117608) (lf 4228112411) (lf 4228112411)) (node (lf 15637995717) (lf 7305766411889671651336) (lf 15637995717) (lf 15637995717)) (node (lf 130857051963562) (lf 6494001599448057430048) (lf 130857051963562) (lf 130857051963562)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 136348502523958) (lf 13221666949) (lf 13221666949)) (node (lf 126455045701766) (lf 12885606464) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 8560199054298754662412) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 139647305891926) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 7969876226739257507860) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 1044949475108126800) (lf 3375405) (lf 3375405))) (node (node (lf 5972860937) (lf 123155772080156) (lf 5972860937) (lf 5972860937)) (node (lf 35738356162593) (lf 6125012661583527231496) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 7305766419586253045782) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391835)) (node (node (lf 1318945) (lf 119852807847980) (lf 1318945) (lf 1318945)) (node (lf 15638077577) (lf 5682263784414951669772) (lf 15638077577) (lf 15638077577)) (node (lf 1007735) (lf 972878685319921696) (lf 1007735) (lf 1007735)) (lf 837755301926486044))) (node (node (node (lf 1138699) (lf 1144016568994218042) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 14630469708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 118761551593620) (lf 6272586620770541846548) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326217) (lf 7969786166841337839658) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 1144037459715145824) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 101165137092630) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418639) (lf 6051252714582900473878) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 7674755370644922777670) (lf 3408183) (lf 3408183))) (node (node (lf 102814874558611) (lf 136347495268392) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 7305649318299359805448) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 8560262110191096102934) (lf 128108608413863) (lf 128108608413863)) (lf 3457381)) (node (node (lf 1008894837821505680) (lf 1144050653250650156) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 5682272791614206427148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 8560289137286418513952) (lf 1728691) (lf 1728691)) (lf 9060139048))))) (node (node (node (node (node (lf 286725) (lf 9060401192) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1008911876090232886) (lf 1335331) (lf 1335331)) (node (lf 51132727140365) (lf 828744804203675660) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147479) (lf 7674593222366639472676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 12886007872) (lf 1155211) (lf 1155211)) (node (lf 837765199679471754) (lf 819276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232641470535) (lf 6125039689778361270292) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 7453376411968333201450) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 2031801) (lf 909817292937314340) (lf 2031801) (lf 2031801)) (node (lf 105785658223678075989245982) (lf 7453205264187376533526) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 8191291228506517274698) (lf 3440955) (lf 3440955))) (node (node (lf 8043492070650799079562) (lf 119852807667752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 8560027915313891016712) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 6272631660065350516762) (lf 135805726941351) (lf 135805726941351)) (lf 3309929))) (node (node (node (lf 1597575) (lf 119856096297004) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 139646433148982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 7453205258689818394636) (lf 14966989007) (lf 14966989007)) (node (lf 136905775456441) (lf 972878685588357156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139275) (lf 116557561380948) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 9371981933915436531796) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 8560027921910960783380) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 8191246178216592326704) (lf 3195163) (lf 3195163))) (node (node (lf 5704491029) (lf 1008892084880736284) (lf 5704491029) (lf 5704491029)) (node (lf 855786745484361882) (lf 5534689829625983565832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 828753600967917590) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 720662262378037388) (lf 622632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 7305703361494888349704) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196222757368004648) (lf 7969903251635556663322) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 9328836662) (lf 2483200005) (lf 2483200005)) (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 7453277330577507614758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695879) (lf 119856096297046) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 123159932829786) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 891813891221798932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 972885284000301124) (lf 3227943) (lf 3227943))) (node (node (lf 86871553228934) (lf 981870486714155036) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117051) (lf 6272568599774962565128) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709555343520) (lf 7969786155846221561878) (lf 123709555343520) (lf 123709555343520)) (lf 3260753)) (node (node (lf 10805829787) (lf 1144040757645852712) (lf 10805829787) (lf 10805829787)) (node (lf 15638143175) (lf 7453376393276635529224) (lf 15638143175) (lf 15638143175)) (node (lf 1648386740299874350) (lf 7453250305681208459296) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506559))) (node (node (node (lf 319495) (lf 954865384912748602) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 12885721152) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544200349672429731908) (lf 6272568606372032331796) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3318163) (lf 7969885243834116915238) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 14630871130) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1071984267011932264) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323024904) (lf 139648446742556) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691389089) (lf 6125039683181291503624) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 7674728322658879438870) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 53330676293661) (lf 126450683002924) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874094915720) (lf 6493920523659648335884) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1007699) (lf 7453367399271520305184) (lf 1007699) (lf 1007699)) (lf 85770967367708)))) (node (node (node (node (lf 548875) (lf 123154362794024) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 123151745384502) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 7674521151578461880332) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7453250307880231714852) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 116553870311435) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 981901273039814740) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 7010483405318030360596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 8560199070791429079082) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 5534653800828964536328) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 8781370837496880168982) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244351) (lf 8560289168072744091736) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 442408) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 7010510420318724866056) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 6494019610548032061466) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260783))) (node (node (node (lf 1335443) (lf 9328951340) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 123152013983798) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 7453223273088327909388) (lf 16040714443) (lf 16040714443)) (node (lf 136905708339384) (lf 7453340379872779288612) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 647215) (lf 1008922873824018516) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 119853479051350) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 7969741118750436147220) (lf 16711950553) (lf 16711950553)) (node (lf 3326235) (lf 8560199074089963962416) (lf 3326235) (lf 3326235))) (node (node (lf 954848892909928580) (lf 954848888547016732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 6124985639985762959368) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517712) (lf 7674593214670058078230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743)) (node (node (lf 87971467526284) (lf 1144030862041055272) (lf 87971467526284) (lf 87971467526284)) (node (lf 12027736550504384708614) (lf 855785093397463048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958091) (lf 6125057710773940551712) (lf 1958091) (lf 1958091)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 123154631229494) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 123157785346106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 999900281742016524) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 882806693175001126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7600842271574581133446) (lf 9328951382) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 136354072559706) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410617757850) (lf 999900282278887444) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408169) (lf 999907981276201030) (lf 3408169) (lf 3408169))) (node (node (lf 1543675913) (lf 8486457122796149047324) (lf 1543675913) (lf 1543675913)) (node (lf 140200551866527) (lf 7305586267904576503816) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913024067) (lf 891813891356016662) (lf 6913024067) (lf 6913024067)) (lf 3391829)) (node (node (lf 10671579287) (lf 123151745204268) (lf 10671579287) (lf 10671579287)) (node (lf 15638077637) (lf 8191264170624869285896) (lf 15638077637) (lf 15638077637)) (node (lf 16040911055) (lf 7674638256163890004000) (lf 16040911055) (lf 16040911055)) (lf 116557292929035))) (node (node (node (lf 1368199) (lf 1008908580172857402) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544200349672429617172) (lf 7305586274501646270484) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3547567) (lf 8191264187117543702566) (lf 3547567) (lf 3547567))) (node (node (lf 10805715081) (lf 123154362826848) (lf 10805715081) (lf 10805715081)) (node (lf 20669939748) (lf 738667312957390860) (lf 20669939748) (lf 20669939748)) (node (lf 53332690001999) (lf 8781559987581718446100) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375413) (lf 8191246185913173721150) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 5100634152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272032) (lf 7453205256490795139080) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 7674755344256643710998) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 123705863954589) (lf 1035951066443415596) (lf 123705863954589) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 8191264183819008819232) (lf 679987) (lf 679987)) (lf 1035913685531148316)))) (node (node (node (node (lf 1106053) (lf 126453166161960) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 136347495530550) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305703376888051138596) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 119856096297036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1117009263874195540) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 6125057704176870785044) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 909828291610361904) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 17046683659) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 6124949611188743929864) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479630) (lf 828752501456273430) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375425)) (node (node (lf 10478164982626875818004) (lf 12482723880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940561512599404548) (lf 7969741112153366380552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870067985174806694) (lf 8191120065332397817882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023))) (node (node (node (lf 1089541) (lf 1138732) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 819254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 828753600296828940) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 8191291207615796346916) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1117015860944044118) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905995) (lf 7453250299084138692628) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 891817192172601406) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 85767007682588) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 7453151213295266594824) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179345) (lf 6494019608349008805910) (lf 123710025179345) (lf 123710025179345)) (lf 3195211)) (node (node (lf 4228128799) (lf 14630469672) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878283) (lf 7969732118148251156512) (lf 16040878283) (lf 16040878283)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1105974) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 9372062984415078187066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 7674755338759085572108) (lf 14295916739) (lf 14295916739)) (node (lf 140203706269886) (lf 972878685722574886) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3288473613) (lf 704523) (lf 3288473613) (lf 3288473613)) (node (lf 11879694480) (lf 1144037459110953056) (lf 11879694480) (lf 11879694480)) (node (lf 6241869901) (lf 7969849205141493235732) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 972888582535184458) (lf 3244331) (lf 3244331))) (node (node (lf 5972877321) (lf 8265123215508996046876) (lf 5972877321) (lf 5972877321)) (node (lf 1144019871287591070) (lf 8559964864919107715080) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859747) (lf 999900282413105174) (lf 1859747) (lf 1859747)) (lf 3490135)) (node (node (lf 14966579351) (lf 102261292744748) (lf 14966579351) (lf 14966579351)) (node (lf 15637979273) (lf 8560289124092278980616) (lf 15637979273) (lf 15637979273)) (node (lf 140203773452495) (lf 891813892027105312) (lf 140203773452495) (lf 140203773452495)) (lf 85771235459100))) (node (node (node (lf 2751602697) (lf 12482723851) (lf 2751602697) (lf 2751602697)) (node (lf 10920940888539839889416) (lf 704588) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 118761551708356) (lf 8559964871516177481748) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227913) (lf 8560289140584953397286) (lf 3227913) (lf 3227913))) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 675621316220600340) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 828747003898052630) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 8560262132181328658494) (lf 3506485) (lf 3506485))) (node (node (lf 87421711769747) (lf 6711246888) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 6125057697579801018376) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 8781559988681230073878) (lf 131407277777095) (lf 131407277777095)) (lf 3375461)) (node (node (lf 123708011454621) (lf 15435874348) (lf 123708011454621) (lf 123708011454621)) (node (lf 14698537163) (lf 8191020978444014092300) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 8560226086891635212320) (lf 2023603) (lf 2023603)) (lf 1144000076319801372)))) (node (node (node (node (lf 1597573) (lf 1138728) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 123151745466422) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 6051252709085342334988) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264484952) (lf 855785095276511268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 702640716170477700) (lf 622603) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 8120901719) (lf 7453223277486374420500) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 1044936280431722544) (lf 3408153) (lf 3408153))) (node (node (lf 237589) (lf 85765531172892) (lf 237589) (lf 237589)) (node (lf 104466155454634) (lf 7453115184498247565320) (lf 104466155454634) (lf 104466155454634)) (node (lf 1144037465621381278) (lf 7674584207470803320854) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522881)) (node (node (lf 88521223397525) (lf 116553870311464) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 7305676339897124077576) (lf 14295801989) (lf 14295801989)) (node (lf 66527500754985) (lf 999900282681540634) (lf 66527500754985) (lf 66527500754985)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 9328754742) (lf 4630585349) (lf 4630585349)) (node (lf 11074289796) (lf 16643981366) (lf 11074289796) (lf 11074289796)) (node (lf 1513262256791060496) (lf 7453250294686092181516) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 25502367836) (lf 828755801064947750) (lf 25502367836) (lf 25502367836))) (node (node (lf 1433739) (lf 1144030862645379156) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 15435874390) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357895706) (lf 7969786154746709934100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326241) (lf 999903583229689918) (lf 3326241) (lf 3326241))) (node (node (lf 5838921751) (lf 10469425180) (lf 5838921751) (lf 5838921751)) (node (lf 96114251527134608588390430) (lf 5682272789415183171592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709958062288) (lf 7231916392896497319958) (lf 123709958062288) (lf 123709958062288)) (lf 3490125)) (node (node (lf 6375596059) (lf 819240) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 7453340364479616499720) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 828753601639006240) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 139647037456438) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 981890278594658368) (lf 126455515504774) (lf 126455515504774)) (node (lf 981901281160872082) (lf 5682272796012252938260) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 7453340380972290916390) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 1008926169741606923) (lf 5435957257) (lf 5435957257)) (node (lf 450611) (lf 15435874404) (lf 450611) (lf 450611)) (node (lf 6510321693) (lf 7453376399873705295892) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 999917876880851032) (lf 3440941) (lf 3440941))) (node (node (lf 5972959241) (lf 9371954881531346681884) (lf 5972959241) (lf 5972959241)) (node (lf 175926223028272) (lf 7305604282303086018568) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 7453340372176197894166) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3440987)) (node (node (lf 53330676293663) (lf 6711509036) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638143113) (lf 5903624713299868942348) (lf 15638143113) (lf 15638143113)) (node (lf 974947) (lf 999900283084193824) (lf 974947) (lf 974947)) (lf 85770967285788))) (node (node (node (lf 106507) (lf 954868683179196480) (lf 106507) (lf 106507)) (node (lf 10994520702001000833034) (lf 123152013983820) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48934106587207) (lf 828747003763834900) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178765) (lf 909828291207708714) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 1144037459983581280) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 909809596355919894) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418591) (lf 6125039690877872898070) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424567) (lf 8191264204709729747014) (lf 3424567) (lf 3424567))) (node (node (lf 120407060603027) (lf 139646432804904) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 7453223270889304653832) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 6051252716781923729434) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 1008911880453079196) (lf 102261292744758) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921869) (lf 6051207673089068548108) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 6494001601647080685604) (lf 135255098540210) (lf 135255098540210)) (lf 3624206347))))))
set_option maxRecDepth 524288 in
private def p32032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c3b487930b9142d605d82d88cc3037420b8660a16709a41688f5d1f7542c6207806306fa0eb2857c063075942b680880788d2b1a5405850ab8c860d02854c0b7214f032416b50a5a0221d12330c27500c61982851c68b01614286058909f8d161eb43398078a13b090c128508ba11602c284dc0b10d1642663d686e705a11e6e3da879b0be1425e3a08438949704fc5255095861e0cea849d0110dd542461ae82d0a11f14ac21e508d836202dc0648643067e0d6c16c4fdf9fbe0952845c6910e231e44388508981920b62810c2b120413f2600a80b11f921972843c7690db5421608390829e6b14ac2098f34a10701b40eb8146a1030d9c1855073837a0204839507f80da041c83c47278f3e1c9a83ec06d029141ee03690798392051a399c7150e6541de1b282d8a0eb06947b25073867605bc838c71320df1da435646c38d8602c2836c217047141ae34680b09f970c3c0588fcb02dd41a61b5830a9e6b02c421e8f350d15419e81c8362a0cb0c1c1b750638c3a0c1a830c107203d417e808868284f70c3c13d505d89a6113c27484bca0b713a456b4fb180de3ec2827c0c9209d4166041827aa0af0b1c1b1505581ea0dac81e50538f861c163da8704a0a31e4436c504f816e0b62826c06b2097013c3804f6980d6013c7b450498c560c2a823c0f505b141163a587150d11410e04a90418db61da4343503f81d60b4a81ec2af05b140ee04380eb013940e63d2871aa06f1da43324259855e096281ac621206718fc3d187b50f6540c605b80c31fd140be036902d820e0522336c44b094a13543364fb1855e3ec27b8cf710a6140ae30186208ebb1ed43ae47a58f4e1e92814c69301611f1e3ab87730f8d1d3e3da874e9eb70b8417846d38da63d6c1655001841e40047dd502783ee0dc2323c60b09e2191a812c2e105dd3f6e0748fda8f7f1f043df8f9ca04710a4067502183a20d627dbc0b7017a3eda80fc06d03aa051280ec36701de07ea80dc0b11f921b5280cc7ad0da5405e107856f04ad40563cf86c6a02707540a550118f3e19da0a5c06d0295403e1ad82d09fc301940588fe102851c0e3e08702a01b03dc805c53d040540267cd8620a00f1b547f582cc8d031ebc34050059f720b32795c5f10c7e3cac3cc46718ce2191a801c6711f39027602b809c9fe7020c033820f1fe6400613e8fff8d8a3ff63d786d49fbf3f7c3634ffb83ee0dd27eec0671fe51cb60d981910162025c361c68b0f5a19fa334c0d7051e0b32333c733016219a434a465b8d861b2c32d86670ce61cc47ee468f8d1e02c2330c0b10d161a3c32d86610ce61cb47eecfdd00f13fe605883ad0d1e3fde3cf872c9feb1b2c3b487309fe7083c1284ff1834a07ea7f7c37d09160eca7f6c09505961a047f5c7af0dd13fa6027807a9fcf02347f2c423019d3f8e3cf86989fc31a647efc79f0d1d1bb633386ec9fbb00241d64fdb810e06947db4fd985763f5e03782589fab1e443554fc39f861b0a7e9c7ad0d853f463d786a69f9f10b429047298f5a1ca27e6c17101623f2e3538fc98f5e1a320c4c08903113f1e073807a9f8b041c0a2469b8d361e443644fc38f5a19ca7e0c6670d953efe026807a9f7b0ac407582d684871b2c05886670d2508ee11d801d0485062e044818a9f77083c127418b821e062a7dcc0b10dce1eb43454fb780aa02727dac0b701720d627d9c06f05763ec610a82589f5f3c8430f4fad85623cf27d5c01f006608e2338c7bf0ce21ec63d8863e9f5303c416b470181de01ea1aac08903150d4e1aa80c906a519be33787009f4f087c11085fe9f4b092c6984fa3895a3e862d5862c8cdb11a43a886230cda1ea27cfc4df03ca14c27cec6030de53e6e3d186f18f6a1bc27ccc65b1f2f1d0421d4f95819a147a7c9c21b00693e4602b823c9f1f18343234f8d83d20d8238bc7170df71f0437d4f8b8e9e1ed43b64f8983ce0d82379c6370c8d19ae37983610cd61c6a7c3c2f11ea318fc7a886f29f0b04fc17e4f838c2a194a350c66d0d413e0602d823c8eb71f043ad4f7f83ee151a7bec66b0dfe0bf27bdc74d0eab1f043aa46b38d663de63d386f29eef184c24e8f75827e123a7b9c2b7050d3dc63d287a70edd3dbe10c821706493db61a383209ed701ac7b4c0f100f53d9e085812c9e5f0e1c7974f65820e04b27b1c12d1ec300bc11f4f5f859a3d763618f5b8f5a1b9a7acc0b7017614627abc0bb019607f27aac72f1ea71e4434d477b8c7e1dec7a8c7a70f6d086e10c821b0bfd3d3e30a85169e9b01c43168617076d338e21a80ce98eb33cc63a848519c53d2e0e685188c67185c3194f4981de07240fe4f4781de3d16035807a8ec71eb43b14f43820e04ba102c0b5018608020ffc205016e07fa7a0c4af0c693cfe30a86309e7b03d479dc36b05b13ce620880090002120429383ab1e6f10e43948f358f5a1d02799c2b30bb53cbe046842b07f5146e04683851e5d145e28d80cb0a2d3cc60e6853b084e1472797c42307f53cb630484a70c4512ee25d863f0eb63cae3e087b09e5308741434f278c4215743d187798f6a1de2792c63f0dc21e5c3dc4f238882110c0674f218f423c7e3e087be9e3b181c24f86229e37045c0c34f199e322a7c24b8ab49e33126c2508a949e2f18243114f1588ae116401a4261843a0ad41304f1389a618e4274844f0975) (ReplayFast.packedGroup 6 0x1e7c3d786c70d1a1c340a6825701620cfc6408565081a1704320804f1b563d1405c85da876f0bdc0e0820f01060a7418782810daa1ebc386909506b60d741d4c3011bb10b2617b820f0106019c14e82c9183a0a2c13e86d70f3e1b1c7dd82631e8e01446c442c981de0bdc0e0820f0106019c14e806b061e040c14086ab0dae1b5436d879f0f5e1da434c86c70d1a1c3435681431f76095c84a834102de098c2b2835b059213e40c6807b03f602c400f8051019607341d483b71c650e9614e806b1c8236346968c39010606f41878103051609fc36d87690d5a05bc0c881931b82412c656409d874a02745df8d5f02a6053c6f18fdb19a91aae040870a813b0e943898e471c822e4c6c68d2d01060c3c0de81030d5605d40b7809d02a637024e6c6410a2d02760c68083053a03a404e89cd200239ba4e6c6d50f5e1c3434689cc813b020c04382810416027470246ab861e020c14e86ab0f221b64140820704163e44702500182ae1a9c73644f789ee3f840a184fb0d3a44341a044f789f213dc84583408e270e9403382a70e260bdc67c8d4316a234ec04081bd04d20374187820f05021b5c36a86db0f3e1ebc3b486770d1a1ba438686ad0162103480084b3213235cc85690911a0d42b60de80e9039a42b41ad81fb217702040c681a502de040463850ad839a0a9c19e86410a3a3f6c29c8c71213f05746b8509981ba02c487b841d1ade35a41dc90bb1ac94006040817502e603f4080818d18e2015409647138e262d8467c81531b0a053c7ed8c808e270a9c0338081037a1c4c187820f05021b5c36a879f0f5e1b1c3868fbb212a442c519c35b06011c4e69d8ba102a6371c0a78fdb196d1a9e0e6853903f90e9680086a7074a1c4c7238e41172636346968c39053a020c18780dd037a00e4145827f0daa1b6c3d787690d1a1ba43868687012a06340c88dc1139a39bc167835b03fe14e40ab8e6c859f0a7416749cd81ba018c14e80b121ee13ec735833d06b6055c0ff853d1cd91c4e17b910f19f10e9680089cd20021a9c04081bd074a391c7208b931a5a30e414e830f00c603740818039051609fc36b86d50db61e7c3d787690d321c343438143212a0d0404a815302ae13e41ad818d1b8239b473784eb8a7207fa1d2c1bd0102019c15384eb175239ec6a18c45061e083c08180d300720a0436b86d50f3e1ebc32f86c70d1a005412b80b106ee0e942b2840d1d4a1a4e03883b689d70a9c03381bd010212cc275830f041e0a0436b86d50f3e1ebc363868d0e1a3eec84a834104d20b241ae864116a202c45b78a33081a2f3c0e6852089d70a9c0de8081096634ec5d08c3f02a609a406e8dc702ae3a2c34987131cfe00e474684eb0caa185418244eb81ba06f4153826902ae3a2c0a98dc700ce0204275853d1d12427c87b4693854e06f404084b306b61a4c7468713839a14e485685188d27040c1538067037a0204519833f0e1e1c4c3cf87690d321a4c0a184f7016128ce15384fb09f242fa275c2a7213242fc27d84eb1465426627c84e91465400672f8ea11b423a0c5df8c5105360204107826901ba0a2c803827c8d4f445435389cd9b1a2d846cc8c1d1b26019c153826900fe0a2c80046a7a22a02040de9113037a020415386a71cf6350c187820f02061c2e0ba86cba0a20a02353c2a7037a0204353835b0d9609a406e906f2232054c6e381571d16273485691170c820cfc84c870aa22f14e4888c1cd0a3d42b6033840d086210d47ef8e870ade3a42838cf570a3d273626689868d9706f40408ba116a20c3c84a810320e205d2353c2a7037a020488b86cb139a09a483791190206054c6e38157039a3a2c29c81ff0406063405d81710a3e1a9c32087af0e1a0cfa4e6cba1163e0a2c4e646cb80ce06f4040835d2222446408186cb174230fc6e380dd0072055c745853903fe06340b890ad0d511b2e1538067037a020418786caa2330a9c03380811a7630341878fbb05163ffc13f5111854e06f40408269058e2e845a8830f0206444288bc4cd1459445688a8d8d05ee33e288ac081037a443c889ce471c8234b461c829d061e040c145911182ea09fc828d0510d55443e04082a705ee350c5a88d3b181a09a406e830f041e0a2c8038280a21b1da4389506f854e019c0de9095221a3eea365cfbb02ea41bc365510d8d8e1e7c387510b9d2e09a45d951099ca6441e17b8d508e771c5439d51058cfe1a963d686a4a20701fc06b828f0086025281bc015206e1b2a880c031074141e60379078a1ff072406750fd816e02ec290501ba0360a0287dc0511ed543e62188596a1ef039420980b08d231a4405850f5809a3d1a879c04d00d63f1a878c0511e8d43be1b58300a1db03e421280cea1d703e4874c427019d439e012801d00f5439636180988e03051c00d8700a1c70acc16c49c78c86271a7ccc0831fc11a2e0588f990d1543863948672a1bf018c0428667216143767e8872aa167018c85950db831a07ea86cc0b10d261da43c986430b91435e1be83f49fbf3f7c05850d585423eea869c0f9219d434639587378f5e1cda867c08b055a033a866c06301621a2c3d6867300f2001c84e50cb86d607ea864c0eb218f01bc15780cea17f06f404090bea18b02ec861c0cd05ad43062138520a17f040c85ec2f71fc142ee01f8078a17300e404c50b78162)) (q (ReplayFast.packedGroup 6 0x1e5e03890ec8f2b1044857479380fe42e23c8c2a11fe51e2e31b8f8e80f3018c03c44bf8c7212fa0b7c08102dd093e033824e813301fc04c427d810609f20b8c08102e105d60408174875f01a41d743ad80d20eb204ac07f01290fc604283f0875701a41d543b380d20eca1d8c069076105ce040817284a7019c129425780ce095a128c06704a109560338254828701940a143ef810a0fba1f9c08507e5025e03f8096813701fc04d428181060a021fac08507e9191631b8644862318ec18844c18c72130225ec63909790c5e31d8316862b18ec18a43138c760c4a3c4c06d1fd11bfe3d386fe8e171ed438546b18f6a1ac232fc79f0cbd1e163cf87848d831e7c36047738f5a428a32cc7ad0cb11cd63d6878a8e431eb439a471f8e421c7a384c7210e111be639086f88dcb1c8437246d18e421b4235bc7210d6d1a8e39086a28ee31dcc3b847618ee61d823abc7730ead1d463b987508e7f1dcc39f46b58ee61ad239ec7970e791df63cb877c8ccb1f0433247158e2a1e523c3c7150f111dae38a876a8e971c543a547698ed21e4a3bac7690f0d1d9e3c887668d7b1e4435e45538f5e154a32ec7af0cb91c963d787248c7f1ef431f47138f7618fa385c7b30c7d1b6e3dc863e8dab1edc31f45f18f3a17c2332c7990be1154e3ba8552802b199400a46638cc6005232fc65f0029197632e80148cb3196400a46d3861e06f4151833a8d33019c86a425980de0962346c63920b9191e31b86468cef072c80e43fb8c2e3e8a1dbc08b1ee50b2e02d8f66850f02341fd40a5810e0292050c08701410976037825c84b701bc12d425f80de097a13fc08b050d09860458f288147021c051414780da051a0c3c0891e3506160448186816302240c2409d80de098203dc09d00f6397c7508da11d06019c14d8081041e3bac6f181b301c209fc628828b032209f436a86db0f5e1da434686870162025401c80450d322efa13fceeb1bc61c4c5df8159205e33520a4c6d304f901ee04e807b0cee05246cc8e471cf6311404081bd054e0c3c10782810db61da4356827f20f63eea0a4c29d1dd605246c68b61183a364c6c2826900fe0a2c107827d0e160b2a0a4c3b702923d7c5d04149853a01b41078e6f02910ede040829d1c822e4c6e08c39061e03740c8803905160eda7e3cb3703262c7a7e2c06d1f8919de04e86771b32391c73d8081037a0c3c153820f05021b6c3b486ad028a3eee6e68fbb205e32f27ddc0810202063c0b7414580da07240a2801b01fa3d9233bc07b013a19dc5d08eeb1ebf371c0ac902f196d1ba637a86e18f2e1b8233bc07b013a3d7c0368fbb0cee2d846c28159205a320233bc06d0cee40b43744677853a020c107830f05021b5c3cf867700ce0404164818f16de0374134803b00f11ba614e8083041e0c3c14086d50f5e1ba459b8c9101ba09a48484fbb80da2e4c6e08159205a32b204fc087013d3d9607480870592063404f4f5f813a3bae0e4814a80f70274036807b1b32391c73d8081037a0c3c153820f05021b6c3b486ad0e26311413f907b1b9a064416481011ebe32f213fc08101fa041c0b78193197901ee04e829d04fe01ec6c980810e02371c070835d0e2630fc0c88eeb006e01447078263051e3fb2775c06d1dd6041c7afd03102893bae0338c3f196e371c6c980e11dd31b1c0ad8e8a9b57104c20e8e89078a3a1a03dc067053a01b4041820f0e021c4c6d58c1d1b0a035c14581b704fa1b543d7868d0dd202c4165826304d636246d4805100f63ab607983cb1b4a10446d14dab853a083c737806d1b56098c0a280b7206201ec71980510592040464f4e6f81fa041c1648e339c6606440c78bf09c67309c0c98c909b570a74041820f061e0a0436a87af0dd236ac1458c2701c242426d5c29d01060c3c14086d50f5e1ba41658c2701ae38cc0c98dab009e3242719c083061e0a0436d87690d0e0b24002809485970a741654dab831a309c0c98f6519210b2e070835d05951c0603681c90e011b2e13e86d50db61ebc3b486e90d0e0b2c04a835b21b517061458289185d0b2604181bd061e1b2c0b7427f853a39046c68083037a0c3c1648dc101c21c4c61c828b032209fc36d87690d0e1ab42e04713809a01b47e3470b9fd61b52164c08300da07240a280290036041c65682c91872035c145804103260ede821827e859303bc050409d813a0b2472f8ea11b423a0c6af8067053602040dd820f076e378c07090f318a20a2c0c8827d0daa1b6c3d787690d1a1a1c0588095008a1a6677483d1077e3bc42088eea876f43d462883b721e238ba1dbc29b0102083c145827d0daa1ebc37480d7074b098c16642c9859236647238e7b1a8602040de830f0206019c153820f05ee0a0435586d70daa1b6c3cf87af0ed21a6438686ad028642541a0816f06b6078c27c818d1b9a3ab407781cd03f50b2614e90f3074a019c1648d931a7630fc17b80d7076e383c02890f11b8e055474586c7810201ac03d80f307aa0f247448e851d0e101402284110e590ede06b80670412098c1478f5f049d0b2614e8083041e0b2467c8c0d037a0c3c06b828b05021b5436d87af0ed21ba434386ad1aa20edc68381910b830254002816e876f0a2c06b90f11a3a098c51982ca8593083c0418067053a070417b82c9076e30746c280d705160d7413e86d70daa) (ReplayFast.packedGroup 6 0x2cdc5e6828b008a09f45e18ffd08ea41ac0998029079a03ec5e38bca9df3055401b8c5d03220114519826b1df60f7c1eb8ef89df73c241ea8efa946703845198f2898bb3164856820f03660204070829b07be3d1462e80f30792315c86b8c54a137083c14d8f61163e426c8098c0ca1370a6c1078f6102aa316484d90ad84d60f7c62e509b8536083c7b0815518b2040c040806707be31741ea83c918a6437c62a5091817202dc1a84fed963e2d440209061166d3d8607081911cc70a2c8204bd18eae0a6c0a4807b17a2364c60e8d85041e0a2c06b8f6116c209a47314f61a1e219dc6c4818d20952f4603d85c1205a371a3abcd8d0eae39020a4c07b21e605245d48bd11b9a379e0ac8153197a41846a14bd196fe3f6c6a1814f19790526879807b02922e845e88cb720c234ec7ed81531b8d3476267852097a32f440ac8dc697a32dfc0a78d3a96ff072c0a543a981da02820a4d09121e60524131826904762dfa0a4c3a901d243cc03d8149215e0ea40748149212201ec5e880d1041e426c02a906102be054c6b88fed1a3a3d846b2803f01a202dc05c82991bce01e27b0c4751ec204ca84dc0b702b2054c0a58c70a12b1dcc34a86730e66426a6f3c6731bce19ea0a4c1491b090ea684890f3212a098c13483a8a12b43cc03d9095215a42be5b08159190241840a98cf8a15b425403d8bd10142006c02a901f02b2054c638509b80f200241d55095a1e601ec0a48b611b0a072c7ed8c810296053c67c45a784a21b1436687250e661e1c1cc83af092e169a848c7571b193ac624581429cd715a42b58eb121463a926dac2bf0bb52f462e0875700f636d473580b9016e039c0768bcb00aa03840d9820f00ce0a640418bd12052421c3768281061a403c1a84bd1a0c22d4408181b3041e0a642098415179e2f443278359061a0c9482882e91f8f06340964e6b80f6170488c8db4978f10342098411082a2f3c5e38bd103b201c47354e3583b214626f8c7690b8d379e376900f213136d68798b37029a404c5a846cba1da0d422e0c757041e0a6403d814904c609a413586cb0b82309c5b78db51be20a2c06b827d210e1a1c84a879d031a0f5c04a80451bcd1706135826904c6083c2e0904d205a442a6f9c3830d25170614c85c11892332414580d70326010482045c18532170413e90870d0e37cc07280d71c6a2c7c1ee8c5c9be73f1c7a390f10cee00dc6f98c2e8b830a2c2e090f1163d38d65e590f11c691b2e134909104d2098c07490f30753401c5bf41498eae083c0a480dd07521b2c8568c268d970ea40a4875700f61b2c05c80f701ba083c857909b01ba083c14c836720c242b40e5820f00ce315c60681bb0206055c62c908f01060a0436c8ffd1faa41ac0b78413031a13ac62d509b8396083c84d8bf1029e052c606509b81ba42b284cc20f20320a04847c30d06a11b2e3ab820f029201ec0e586cb07524262365c0dd0532020c14580390d9537ce0c680948753052406e875700f60ea48898c91223602e405b80ed1bd6418468381030376083c03382990106422c0c68df305020c341ac835106b6423c84d4df38db23ff47ea906b02de104c20a830d1bde37cc3278358a2370ea403d81492226324488cc0550141445602a809ea227053c8098d06a21f1594349505182de4144140508f882a104c6f9864f1bdd0ea60a4875700f60ea407480dd211e401c71143a98752015c73250b9a02201e2732c0e901410ea60e580e906ce07ec0d280dd0752053c7328289029634721d4c0dd041e3fb464f41498eae083c041807b21720524613828b01ae0ea20a4c14901ae42668168c488293083c0419099163e0a2c0a450f780a23d127d1cfa30dad43b615f8650829305241ad8301176543961ad8202a1bf15ac1bc90371fb9435e2b584111d4143562b590bf86f20eb285cd09100f643cc8168bb2a167109434943a982920d6c1d45095984e38cc84a8c909f8f2c7c7e39095166d42668789098a15f3124856c28b1cc5428e15f909d8866033a84cc20f0b82398a84ac041012942468798b6ea11f083c7f6c29905123fb2821c64f0a3d400632782bf06ad39b62b583b09cd70afc0674e65841e398e14c8fec8eaf01ec8218dc11cc6423a2f8c7570be1398e07081b3053243cc61c828b0322412c70280511e8a02dc0798e6b200232b48308d2d00ca055473683d50792398c7328045080a104478d5001829a4002847cb9302b232b483081531a59422e02a80a4a0bb28cc0a44f2985160a640418f29000e0522825c0430416410604a904104f9410e03d8e53205b0d9c180501d8c7e1c7c1b05017837e1dca803c0570141400e20a843aa003052c6964ff38df61bba7f7c2990512082c7f6d00704f93fae0278f449fd3064c7b94fdf820e40c40a34fbf81ae010c1478f289f77093c7e0867b00f13e8e80a86989f1f14e429e8e8d08263a22386c2811ffa1c327b9c10105913d9e12a8f5f9fea0eb227bc1c509ed052614c81489e5301fc7f64f1b80fe4392750c067213936860338fde8ce318dc338472d81aa1cb23e0c0e50875198604286608f7b105c86f47bb853642ca32dc0690cb50b2615182c884f7020c13d47b981be10e23dbc413211d1ed614e90908f67021486b47af854e42fa3d6c069202d1e9e20c8fee8f3f18dc801479d80b63d8a3ccc0f11f7d))) (q (q (ReplayFast.packedGroup 6 0x3be46a84e2fa1de083c75c8ff5041e0a848778eb9061e0a0436c8fd5037a3be407a8f651d8603240e48e2f217640ea761d0ef1d723d9410780f503f606347614f65841e0a8418782810db21c440de835b0676441c66481c9028e040400d8f649df3053c6644e97882633aa717c2a1041e019c18781bd1b1a0a0420686d70db240547ea8e2f1cbe07240e68e6b9ade104c6b94e5f810e07ec067806d217538be0a782f7193e099434c4dc18206053c1648cd497a330e4150820f00f638bc5e88b6116de30bc5d98b611cbe03e46e08dcd177d370672f80f91b822d4408382d70192051a72fcbb31796397c5df82b1054206cc107836520c22d440818dcd016e03ac58f81911df1397e0d9820f00ce36342098bcf1b8242145a84dc1841e0a8418782810db21c4408182f70592078c3694c2f96de06cc59b90d7029a3fb486f4bd198720a8403d8c2f1ed22f42617c0f11fd643ec150820f185e397a6c4ccc91bb2056c76b4c2fa1f603c403587991c6630bc6e68dc097a343ec6c28c811b12052460e819517a1397e8798e331d2d38be61c82a1041e01ec72f8e6b1c5d43ae1878e6382060bdc27b86aa9c5f03d4150820f1c5e2d8459b8e63031a437c1b481cb040614f429d8bcd179e05440df8fec9cc72ecc07a836b209207fc5a8853d02a22f32717c2a121f638bc6c48e63031a2f4487a8c1c9cc734b46cd4e2fa1f60a841078e63031a03d487a8e471c5d398e07a8d2d1cc5406e87990ea9cbf01ec61c82a1041e397c735d04d16c239ac751c0f505b539ae1b48bbf0e1b0c3c3868e6a9d2f31245e88e229cbf01ec61c8e5f176601ec61c8e5f1b3601ec61c8e5f1d2e43cc0d64e9781ea398e8798ea321d5397e1508e5f16c243ec87a8d2d1b1230740c68bd09cbf0dac65680f50542083c0338e631cbe07ec0c68db521bd397e0d881cb039a2efc72f8bce9cc703d487d90f51c8e34b40c68e2f985e37066288bd11c5d30be1648c2f02022f445f84d2d81ea3a5a656c20f1796369467380f521ea391c62b8fe91de130e661c8b931cc637040ac8153195a40bc696438b87160e242ff4fcb8392402a731ce5321de01ea72fc4131b19381604182a31f9530e603d8f691871363604182a3061e406a61cc07b21f6381410580f11b1a32b40808c391b8205340c78d2d05923d8472f4c3980f643ec7028cad1b1a082c07890f518723fa4731511f9f86094288ed0f11c1e099c1ee8e8ea23741fc6065113856242ba885cdd91b530ac46d1c365215d051610781448f2343c46c483c507ba0a346d18da90ad6099c3c84ff183963fc2884d10901aa038c62b5109984e03646f550ffa09a2eca876d0ed02020b2462880d51bc543b664880d517e143ae75c820f1fe9437e5df8f73166d3e8e7d18280a1af2cdc0c78b6ea19703ac80345c18326064465b904d1b8d094e2e08252a15f03e416c50ad88261dca84dc06d03aa033a81fc2b1207d426629d8202a0bb00bc09650518e9610f2825c1ad20913fd67fa8c48a09307248654c2f985e3fa464f4ff59fd233227f6cb51176641847848b37061a04048284f61a03e3ca600d8f449e130754158836506a13bee87a8c0c9df3423c8284ee986d6366a764c2b305ad3b0e164810119913abe03690fe9d5b06f40d98de29d5703240fd4ea986d23a9615890469d470da40e581fa9d2f0dac0fd80c91e7939ee29d82009cd70d6c1b586d320fe4422731ce5f1c8f0ac41b482d89c330c3c15186a52032379c00882809bcf0c3c0de816e9b9b0d946dac2b105b136661a280ce9aeb0ac40ec90ea9a8707643634ce38a5a10e265ec37907550526035879880f7052474b814900f639fa62ec2511753004c1d64677886a19da519c4310d251d5e14d85690b891b1e15f8ce28b833fd41d8407b8292366c3ab820f053601ec145827d210e035c0418067029217040d981911ec240a4519804517663b0c1e88ed508220efc764407b8292366c0a48c490b82052403d90f3176605640a98cc920c2354233bc64f1b69052603d81490d8e391c73d86771b9a31746f38ba898bb311472382a11b3237340c880d517a23864040806700a232f48308d431e8a03cc75481551d560f541e48ea31d4a011462e4cbd988a391c1508d991b9a064406a8bd11c3201440408067197a01040ad8f451d5603cc1ea83c91d523a8c7528c5d880a10443964bd1851a412a33bce7b188a072c1b386771752034c01c8bd1197a41846a18c5d02ae3aac6ba90491d5d35d615080790ce63f4c84c8fdd017e031405c8e6a99db19cc03c4c5d84ca08ec70c4bd18396053c0a58d42946700e406990408cef19dc82681ac8d8f052403d875700ce0a6c5e880e10d8e364c60e8083041e0a2c13e8ffd146632048308cf9036a41ac62e815316c1317614d8d93183a083c5198c810516020c070804f20ba09ac7a28ead1b5128ce07081950082398a363c6c7146605640a98cb720c234ea188c2e1062128ce14d820f146600e47b04a3382b22fc4830815318191b1e070829b00ce28cc61f8ba10d8e34ec830901f196e006c77446c7829a055465b8e8b009e1b1a5e3c405012d28ce84d8037178e3fb462e819100820114519826b19da41846ba83d71ac933b667683d719b1317662e8c0d02b641845f84bc7a13600dc10781b3010203840ee829b00ce05340aa8ef9163e) (ReplayFast.packedGroup 6 0x37c06981451bd637646c2820f02e60b248178d068593076c6d48de283b70a84107830f05ee3e8a0b9cd851aee32440b98de3203e3c24088832482e7040408f82c8828b05cc0a28d9b028a076c7ed8c4889f707241b4820283b7051476181c91c8e3ae40ed8f652015076e664815d1dad05161b58145183a3f6c640814f02ba33e47e58da6828b0dac10781451fb6446c081815718b214f410181ff039606341648c50828b083c0ed81c9040614f40a28bf102ba31620a2c2a116fe051466a815d1de5076e674853d040607fc0e5818d1b8231c47b98d5e82e7315c0b98d6f029e3f6c67341739b4a0a845bf81451de10526082807b02e605245b08d8500d603543cc8c1c829305cc0828c3900f605240ed80d11ed22dbc06a9119163d076e150820f185e076c1ed8d8883b701ac06887991c663734876414982e6041403d910909f605240718bca82e7076c0b990fe83b705cc6cd8173020a034461c807b0db21c340ed81c9166e0da40fd86ab03592cde80d8bb28f230da40e582028e1b0f6c5d946d9820a05cc65681730d5743cc5d94173820a30e436c817320fe1aaa36ccb6121ea307406c87911b491aae03d810501a230e410781732092063480990df21ea06b20b9c173020a02a40688c39041e01ec1b586d9209a2d448898103041e2efc35582c9039a436a36cc36b0e1a1b6429e820303fe072c0c683db21bd1c366388b371c8e3fa46af46d982061c341648e470db11c360c68d2c8db333540a88ef282e7041403d817303ba038c8848149179505ce082807b09f605cc3868105187201ec87f80a901a23da41b58b511796040c06c8b1f034a3fc435386aa82e7041403d84fb020a30e403d8173176643cc656417381a20dac84481728d570a841078bbf179e0c3c17b82810d561b5c36c8fe30e22050c27c834082e7034472381728e1b041461c807b0e1a2f4427d4cad9daa03646244bd19ed22f2c06c8fdb163d2f3624181428e1b13ec65680d90e1a2cdc0a88bcd21ea316259bcefb16a11c3659b90f517e113ee5b78149221105ce068820f195a03640b941db9dae33240a88d5082e70dac0fd818d21be43d45f88f7318a104165e8870d020a36140ac8153190240bc67c41058e1a2f4461c807b09f604140b990610562442c0a98da31aa105ce03d8c3917a21c3408284fb02e6076a3acc0f905ad076e3ac902f03b51d667e28ead041e019c72f8d8d0eb2057c0a98d711ae610741e08d68939b00e40c880968eb30c3c150820f00ce020c6838e631bdd05ce3868ead00f630e45e8810509f633bc0eb8e5f139a054c0eb815f1ae214dc10782a1019242bc18782810db21c447ea81d706b60cf4320851709661d640b94cef9f8a109c75682a1041e397c18782810db23f5438889cd02be054c6b8853719de190419e81e302e637b6259851899df14dc57fc4270a3d273610782a1061e0a0436c87111a0e040c0ab82f70d5637b41a084b30a6e2732082c10505622bfc05b81d519de054c83b8d5099df0ac483b8dd895ff041427d8fc5056233bc0a98aff1aa133be1588dd915ff0d9416a410589f640bc08244f789ee104c20e8efc89ef3c1c2088efe820b13ec0828ead0542083c03382c11cbe076c1878d8d09ce0a0436c8fd50d7a1c4427b8153209e02dc1ad833d0c822bfc28b84b302e606340c8911518192bfe29181eb0eb306340c88fb7181916162bf85850bfd13de10782a1061e0a0436c87110dae3f8c6f58d070822040c0ab82f70d56050c36983410c16113c24683630e3e1d62082cfc51d5a0a8410780670106397c1878d8d020a39ac081815305ee1aac27b8dee820b083c1508e5f061e0a0484386870db23f5475680671b1a139c717835b1cde054c0f18d6f15fe33bc16481730566001408282d301d6303404b8407097539be10782a1061e0a0436c8711081a341c08182f70d560d0425986410a41397e6f181531abd38be150820f00ce0c3c6c68281081a1b647ea87110da60cf417b86411a0e1484259817502e6133c07e818d032211540978055181913ee033820f054213ec1808ea299d70acc06744fb9d4635dc1ad83651d5a397c737830f1b1a38bc14081d70db23f54388833d1d2e03e47568ceb09f605cc0c680a31c653a8e66481591bb139be1ad8d771d5a397c1878d8d1c5e0a040eb86d90e220cf47378e978202056435584fb1bdd39be74b8ce69cbf33540ac8de29c5f051c00d80fd1cde0b24075818d013d35de6bb8d0702b231c26bbc14f02a63242386c07b0e1a3ba47514cdf81ea4222386c07b18722f4466f8ea90e1a3a8a677cd6f082a35da386c2a1041e0dac3868eb899bf03d466f8ec3039233bc1b48fec99df337c76181c91df238bc07a82a1041e019c75c830f037a3634140840d0db23f547b28cef1cbe3fd27b2c20f1eca3fd266fce2f01ea0dac66f81cb040614f40a58ce999d2053c84f4ce998e2055c6744cdf86d603d41078067207607ec66f8087035940ee10781b10392073481d8101029e05746af8d71059214f40c681fea0770a8410780670106335463890eb19d5337e67780f503f6080c3cb818d0a7a14ec81d8cd519d6337c0de841d1b1933be07a80c9056607ec101818d0a7a14ec677903b820205741648ef299df33546778ceb037a10846c64e2f81ea38bc1b481cb1fdb07ec81f81ac9d87)) (q (ReplayFast.packedGroup 6 0x9a41b58c68901731b40148019025a02fc0158fd701663d1480580bd010e022c0448c67027e323c0fe909f166a202a84fc1e51195323e6368161005200640968d8921ad31b60b08029003204b40598f452016021c04580891076319c17082f10dee1ad463684d909be212c6c4884e98db31b464781e502a6213c2558b38991f065c0b6884b095a35a2636c49302aa35a40cb816d10950586645816110761f6c42182e105e21bdc3a884e32112211a633cc6718be0d9c6364c8b823e04943f24161811a0224645816109c613543ee87eb05ca0bc426784cd0dde111c3f484e70eaa184c09f8499091d322e0148019025a402c045808910ce0b9417886ef0df6229c438c613027e319c17e41618052006409680bf00563f5c0598f452016022c04488710fba1f4c17282f10dde1bdc37d875102c22cd46458b27027e1fa2645c2e502a6057c63382fd0bc211a259acc871656318417b8269191e0d94645416185ca0bc437b86a10052006409680b31e8a02f4045808903ba0d9c0fe8161095e2cd486848718052006409680bf00563f5c0598f452016427c40082df05e21bdc350875110e242940ee836b06ce05842578b3518ca09a46344b35a176055c17b8cae82c3058459a82f7165d4296043808918be04fc435487190e2368c435509f8052006409680bf00563f5c805909f2149317e62f8bdb0322318286bd00b017e00ac7eb90a4a1a3319c63650bb966a055c66b50a585ca022c04482f10dde4294633813f05ee231c0b68c7a98cf319c1878c5ea14b0b9437d8703062605b44638f858c263e1284fc029003204b405f80b31e8a402c05e808d0112133426784e7088e427c285835905ca413c46e82f1066a1bdc6368b350ea2055c234509f85ca427c17886f70ea2128c234509fa09e232a844c449093211a2827c4e30c2604fc24c8121091e3dec234504b89a618fa824c46920830bc481fc6f90ea540ee04380890355406e22a84cea01702f401481469feb1b6c3be855a98fb021c0458089182e360c0ca8c7c9fe323b419a884a96df105c5b7466f8cde18827f6c5a1103d3fa63048fe89efb3df43e24fe985fa188c337c66f0f551e7e27383350f3d3f8e7f982fc9f970abc7d64fbb80b20282112c223044a17fa7dbc083053240a27d6c21504b53e8e28f8f8f816e11127b9c41706fa0ecc86883f49ecb03e42224f5580ce082432c4f0988360df42b783b29e0f15bc1d84eff810a10643b94efd84ea396a77dc2a7038a1a3a77cc05505b53bce29385049de303d4774c1cb019d3b5607a8ec3839a033a75cc2ad05ad3ab61568ea3842e09fa74bc1cb05620da41a847bf8f7e1e82748c3ff07fa2fb2747cbf502ae2f6a746c2870b793a2e18086309d1303dc0748bf29d0f00e41ff80969d0b12e41f74e838b12096a73fc1bb020605ba73dd0a5087539be3b887129cd7022c15b80ce9cc703fc0818bdc9cbf197433a4e4780be08fa720c20b051a4162719c29904160a2413e4e2f883e159c1d64def839e37ae08781469bc7074418d82b706a1376618d83b685b703ac05042d585b602e416a4dc19ef21c6a6d5cdab06e930e61948c389b5735d42a34da7849639326d2c54b0ab9368e224849508d104c609a801b0261366e15b83569b1b115423b4d89895635a26c2c4350bb535de07684449ae70b7c37c82ee9ae307742a14d6988aa11e26afc74f0ef2156c2f584669aa3115423d4d2d830206b2683c2df06660bf2383c7071ef23d6a67cc1f706dd33be0c084ca99d7180c3114ce98e4a1d0a66ac7a30c4532b63d284690bc2188a624c4df1891324681c8360990307d40f780ce98e318fc2ee8622862f0b8418b4c51a066188a624c08100fe30be0f381988ebf1a34617875e987307741b74c2f8f4a188a5e8c0670e623fdc7e0868f001a09425e7c08508361dca5dfc08701d2033a5d9c01b04712e86187834096ff03dc73d4b6f86fa2d861d690e100f12cde21881c7030e13140fa85188f33073407b90e88e5b019424587a71eaa050a386c29d06ba0cea36cc03f01ba09d403c46ab853a0d74814910d06751706087907a830f13140c344f78ace1712164c2b105ad05ce1d083d308f1052608481c7033e02c20a2c2a1041e4102082c0d9008a101404c407b8162062408b84c880ef01ec03b8e41020a2e840a28dc702b2054c65b902f1a75051673f810517420dac0a28173029209b4747907f061634ec31581571d1505ce0698fdb187d05260a2814920fe34ea0a4c105174205147ed8c3f007205cc0a48fad1d050526153814882e7081c1048f811c1d052617b8fba828b03d40828ba1196e053c0ae8d3b1d1605141328e0f2196412a0a2cd9301ea0dac0e482030a723a340df853d1d123e3c65b803b01be364c040806716fe3a0c15390a0820b364c0828dc721f6383c078806b0102019c7b48799196e3d1461f815b029a011c00d80531d1634ec80f90831d0a0f6c1e48e8309ee3a2415384050e59041603581451d12041406c8799187d05166c990fb1c1e0f44742804b01e24474104808100ce3da47238cb71d0604041ee83c5054e3a3c743856b06f240dc12841059b263a24078806b0102019c87a8f47187e391c00c803700a617047418e85054e06f420280970cfe1dcc2068dab082a3a3474881cd19d501de03d8c39020a03440a4807701b6) (ReplayFast.packedGroup 6 0xd7e199878b06be438638f87c8a1bf098c5d650db830206a286bc6f105e1434646481e9110542ae85588af8c56124c25688aea177031405a82d8a1730d1c1b850b39e5a0dc2457c8af018e02d4222482d845a08c44164863824a218a7bdc06f00d63254643826d16552f4e6608b3104da32a2457c07100d62f4c1f2487f915e07a443f4bd3871e2f4c403880f100a1ff4825861309b61124703c48f1ef6119a5e9d00b00de01ac5e990b31703381c1368b80a16701bc035826704e62e525e9c06f00d62f4c73982651c7142ae30a80c5016a01bc036806b0c5e0f646a98e55176a412c13482d71d312ec6038806d00d6353c5d881531bad412e403813f0ff9412613482651c29406e1328bd29d2b01c40358bb104d23a52805c017004a08fa62fc11f18bd3fc62248e9d1ef63dda796c0c5016a0b5a74ec1251b453a067a28e6f803a3f5a386c1b70e19367e14d8ea09acf196c1284cf7841232761548250991311dc0994c6d8872313e85c8744983315542de4c0f819602ec1014c09870a0a1a262c4c506a92ff67d38fd6929b12e40ba48ff838a0aac85548fb8376040c0a148f380ca070c81448ed81d2068404f48dd898e3cba467c2a104ad232e0898146918f07040a148c384a222ce36687150b8922b664485c4914f181c3048a249143047c092894c8fc7047c09287e2912308cc116881090f33274651848518c521c6037825b0056033a42dc7a30ef2156a425c6190ca1211e1f390b307d5210e2f682f2906f17842f190489057072c7354825835644640d44813803644023fcc33306c11fa602c80a48fa7185c317479fa23e01e203bc07710f11ade3a684b58eaa123a03bc077096a05842578631018202fc046808b0be6185c30a90a4896f138c0909088896b1adc48940778d6e244c0b087d300ee12d425b863b1196229c25184db010e022438481dd035512de06080bd010e022c044880b0356209428c8c4f1b3e3a04187828b1d7e0da474e44b580ee1f4c0b084b5101612dc3f444b58fa612d225bc0c1017a02244638519102512d60b0879f104901de046808909ce13343e9882b09ce216c03b87f90ca21734172863b118e234c46784b7096a18442a58f2a8ff3058405f80bd01661fe2415c615118e232c27688dc8ff30d6416b836c80ef2004046808b011201da3e9c1611002216c805808d010e022c04487d309ce20dc4158615027e18bc31883d907a601dc3ed87f8906f023404484cc8fb71f6c60783fd18111fe644d84e9112d1f6e1ff84011acd1f4e3e9816110b6402c06080bd0fb6146441347db810e00a400c8089101621c23e9c85b02c2030405f80bd01121f4c28c87db0c2a0d644158d9f1d7e0cd47f8816d0ff120ae41588e109e223b2415c4e909f223fa3edc1610c6212b43ed4827827e355a409c16d1b3d1f6e0b087d30f3e1f6a400c0bf0fe700ac7eb47db818202f428c808910561f5c413816d09d2367a3e9c161101620dc3cfc029003200ac11e812f1916204c64d47099cde14c235bc85b201605843e987db0d6e1fcc63680bf0056022426c816d05ca18ec67b863f0e120c4c17b8fd71b151ade41b87d30fb61fcc31d86b71166138c479863f0df2200235bc8370fa605843ed87f3011a021c04486b71122024c2728c1902da22b463484cd0f3e230a35bc8370fa61f6c3f988a109c618ec31f86b702c202fc05e80870112024c60c816d11ce31a41ac836f03ba047c0ce483b8ea2119a3f5c4e118a11f6e3f788fa8fa7210c3e987eb0fb5200611990248fd7202c31d883b0fd6134c400483b810e02240d6811b20363cb23edc7d3011a02243ed84db09a622b479684cd099e1e8445384e7088e1d547bb47db8a4618ec41d84a10c76427a3e9c5230fa61f6a421c63b09be412c5fe88430f62202c3ad884b02da1a344234bfda096137c31d870b0f462ff478b849b114d2ff626f863b0e161e8c31f870905ca202c5fe831302da3c5c24d88c697fb202c5fe816d11cd2ff640588e7066a0ca4405900b106e137c31d87b10eb6148c06080bf017a021c01580890d1a237428c86550c32096c5fe8093112542962ed85bca097137c31d84a12096427e3048c50a097128426f870b0f46188c3038846a0371e8c3788f5a995b0bc4647c6f90f56188a633c55d0deb1df437a4b3585be047c178484f85be0bc23f7c0870112319a3e9c63b109e1f4c7ad8b350df21fbc4214c898ed240a260dcc8503222f825fecbfd182a0bdc60d4c7d9ea24092636c80b11cd204e1168233102505860b0830698d30234044850b0999308e0458c7d184606440c98c88984731f4043808b17ca063c6114c6783ee06aa59ac4db09421c4c36a8751195920ee42188b3100340cc796416182c240ec0fb8801207607dc04380891076202c0d6811b05be0bc437c88e70c7218fc26b84d3113520ee043802900320224438444b889611a2400c08700520064044883b109e0b843e982f10df22004438c1330359200631d87ef9016412c42547d3810e022408d81ac82c3402c0b08801023e006405f802b1fae1f6c3e987e9027e0fec3f6823f0fde08c41258d10900300a400c812d2016022c04488010fb61f7417282f10dde1bec3f482e510e1202e0468089203520066368029003204b405f802b1fae02cc7a2900b010e0224405880110d604fc6328b2718be)))) (q (q (q (ReplayFast.packedGroup 6 0x9425dec3511779323e30a862c979740244274b2197961004590444b89aa112a5cdcc8f1eb52dce2f182f096b71e8c109c6f1109d084610982110cc92c4e12588209623190428f48c9a1be2e6a45ac7f503ce222a457c7370d89165637882f48b2316542f98590910b06d45ed487f86ce080a428c37d07dd21363d1880f8de20bba402c80516562c340c88b28900b2014589819316b520160ca818f1621200e119856288df030c05a82f9840623d2169c8b5109a0b4c31585ab10ae01bc03682f91106200c442813f0496349a17cc0c3016a080c037806d05f243440f4813f2232349a17cc06f00da36fc680813f22110b4e42684ad05f211bc169814f02a6030c45a80b50406213424988af086e01c40358023002e0f941c7880f10a204cc7bd880490a31124235874f0eda196a407c023002e04cc7bd880e8cb7136c298446f85a60be40a78153109a124c457843700e201ac46484ad07ca22941c784db0a623e2c23742f985a6030c45a80b50406213424988af086e01c403582f90cb6056425683e510fe0e3c868861308921adc235465b81be031c061807100de01b46858d0d1a0a33fc28f826d082215ac32d8b6110a209425b0c013000e2d8217cc8af05a6037c06188b5016a080c42680c700e201bc03682f91a1634346828cff0a3e09b4208856b0cb60954428c2a9054e343c3278d0285f301bc0368023002e0564256813318ee31941368e6885a7030c45a80b504060314037806d00d60be45ab8b45168239a413582d316910be606188b5016a080c4268493115e10dc038806f00d6215c09f88831192434425683e516e62dd45b38b6d071e3acc2b582f705f221448008b6a9a97185431748f580da01ac78848b5909a12b445a88f50b56449c40d4d359e5a201247ac84d116a18ac47a806f00da008c00b8d27029e04cc6554bad8ce61ca41d548f580de01ac5c648b5909a22bc21b807100de01b40358023002e12b41f2838f116a04cc5d68d4b1c0e39e413a88f51a6939e6037806d1cf23194692815906d633fa73cc06f02a6053c7bd836b1951381e037806b0046005c099806d004a2e6c5978b45029a2d9c1b58b8b04e208fc5bb4d4b909a12b4038806b115e10dc1f2838f116a2eb46a58e0704d62eb41338023002e04cc03580251cf208fc5964e799cf201ac00b8025029a43ac11c8b78a1d701ac00b802506d608e45b24e79802e01b4035802504722d0a703c06d00d623d45ab4d4b8046005c099806d04da09a447a8d4b18ee0dac0ac8d0c975b203c3fe88071e06201247ac023002e04cc47a806f00d632cc0a78b9a91eb412c0118017026601ac012823f11ea2cf45c3814d04c62dd41b58bac91eb053c1328ca6916b2134249862f0c02185c75990eb1cf221442b58ee490a3214c45a88f511a2136c224813f1c0d213640d910110a221340378017004a43d411f91071bea38241b5826f1c91441e132826922460dac70d5101909a0c048834851909a031406180b500de01ac00b802517aa2e5c880885104062dc416c8bab047e2e0c1318e6890a301b40358b53209601bc0358b9700da2d4c00b8025047e2e0c1318bab06ca2f0417b823110a144b617b87fca25743fc5a2815516cd43fe037806d02ae057c67f484d915e10dc038806b109a0fa431390f4909b18b487f884c9c8b12146884e039c0609bc722512984622332893c85704962412892c26304ca2eaa885c6f505dd424e84982cca00340042ca48af915e0c04885512380da01ac890cd211706054c6db511f82a22d0a88dc26902ba3262889cb4902a22cc26fac06f00da01ac5cb8d339a62054c6e148afa21622bc037806d00d6005c0128d33109a2e5c698823f1c12054c6e1836b1c9209bc82548ef80de01b403588ef168a057463248ef80de01ac0ab8151165d21366fa8017004a08fc037806d093a213440788ef027e08c46884df5802e009411f806f00da01ac40388cd04622ddc0ab8d109a6722bc6998eb30c5a37d487fc5ab22364422796c8b504962102759c0c7018643fa6fac8af00da01ac00b80251bea2d4c8258f2d1756098c11f8b829beb442c457911300da35e482582691d660dac0a98df4a22734cc45780c7018601b4889851f0a321854796862d1a8e09a4403880f0ffa3c0c4028455079e11da889c017004a08fc8258f2d04d2099470d4d33915e01bc0368017004a23545aa8d331af639d48258265047e38ea699c06f00da444c69988af11aa446c88ec6171f41446e24e9119909a23d4125880ea22722bc46a815716ab01c4036806b17aa2d542428bc896e7030c05a806b03d2080c5b9510b915e43d2884c8d1108a092c4035101818e030c88050f5818e030c03690f5220e055c8808d56a20f031c0618edf220318c487fc6150a3d43d606380c300d618c430a851f177142ae5db815516953c467828f11166601b40358ff1829a2d2a788c06d1e0a01ac5b44f059e0a054c0ac8c6a9e0b32340a78d009db7095c34d81429bbf054c6ef4e69901e07a440148af818642ac063851f1db601b473488af21ea214c41388d09e07136c7f84e7980de01b40358023002e2e64699814f026632c2734c0c7018a01c403785650bb63c0c73b8e690ace39e2781cf111e0615a47824f118ad615bc7884edb8c560f6476d50f580e201bc30b90ed8aaa164a875c0711d9d) (ReplayFast.packedGroup 6 0x472e1a3836ea3930d1c83251c7835206b4074820298e31eac6384a0d89ba134c50651c5819a14628e1c3470ca947060f98370a2d7111c2f7916aa37f17d4238862ca37b08b417751bb823632b28b5d16b08f528a651484d7141d46e6116918695df024c57751a189e23e7a7c8cf9123413c9e815880f9e4e1e8c2f6880ea217178c885517589da45d28dbc233046225d2335c11f03c619aa421cf79108546d61198d7292fb08cc118897ca07339541348bb483cf079c81c51b39ee2188a8d8c22d137146be2728926907720ec3bf51ad846608c44b651ab8ed21cc266ac2df0f3633528d4c4f91565135626a84e109b629ea8d3c01f1e8946962458bf6a34708b44d54d8781e2361a8d0c3470dbd467e16f913105dd46763ba8730a33708c44bf434f83060d3c26585f50ca9466616f86110cc9465e37a82f4a32b45542625161889245844275193a31a1c4a8c8c233109b213478b518f8c6e18fa8c6c7512299462e820914ca2ff185432840a58c0a45fa02bc05701494626119918785be0bba796cf2d0c7d35ce6b9863ea30b1be4179518389be1394539516389c2136c2718948a03b0ccc80e4f9b8efe1e0437c87511f360bca41bc83722c519ae199866a9f3717bc236461f9f36187a8c0c2311b4945fe2cd8620a2fb1bdc37c87510c7e179c236517b87c2014c1f446df8dbe19523bdc77b0ab9213616f884c93ff3d6c17882df13fd16562ca8622a2f3182c27c8670a2ef032c1ab517589e22aba8b9c109025932461998c90a2e324548b7c8f709e2235277dc6071df545b6018801f026545ae08d82f0a2d30b7c1795067a0ce188a336c1250cd9459e3a8877ea2cb18642cb51638c461e8c79ec6f10e9e3cf28b0d03f08d119ae335884e9f230d1c7c851358c6e44d25b9c70b0daa1e8c7bc8b730c41457e30b858ca2bb1bbc1774a8f89da13c454745958b2a1e8a8adc0e50d1540e61b190390c41456606482028f7f1efc3114b5b96b63c5a8aac7530df2213a648cc911e2d44e66618cd30c86333a89ac70b0f4640aa322c56b0c89446615682d8a09f1e8c30f4fdd999632342958cce9f4740fc17a4f7b87b23dea7c8c5b90cad3dee1e085909edf185432a4201838e08027b0cc9319e214ac6794f3d88d217bc1784f078c6e180c6284efb89363142636c0df18d905ce02f81729c0b06f47024ef3883a446242dc59b10b53bc607282d09d3b019c77d4e83884e3e8a740c4131de51cb60e1872c97430a8c5d044f7883e13da709c4150f811ef606f87bc8f7703743dd46c7810e1b1a27dc0f509f5383e0218f7a9b47136c74e4d87855e3a024a6c1bf12992f360e18bcc978f107c7834b7f81b22f1a583c2b11de12bd6224904e84f70a8c13d47b781c61eda3dac0e10f692bc620d83f49203105c3d947ad854a1eb23d3c0690f4d22e610f825c9163103c89c479383a644d239fc1d321d51c0e0208fdc8dcb0acc79e46e3857a3a0a36ec3330f15131626d8da2898307345bf44bf81e23d82205c0d30f250a4e0e984c4830f074c0c34261856a09820ccc08500fe020c41a890104660a4c37284c103322bd431f41998982240444f807f010a020c41a823305261b8c39f840b072622e436e8703116221dc3ad808115e2364c707819900ae139c05284bf03022392578c4c1120201fc0428083106a08cc14986dd0e0622c443b86e5050a3e44583863e8983240403f8083106a08cc14986e50b6a1304578863e898316d4480889f00fe0214041883504660a4c371873f08160e4c45c86dd0e0622c443b875b0102066427384bf11ca131c6c38f6f1f210666042807f113e020c41a82930dc61cfc20484370dba1c0c45888770d6a1b948aa84c10332237c47286390c7d0666040807f01061fc4052819900ae14ac70951578ade359a478c1810999237e0c084cb0bfa0c92458c08101060c5a414c4350572033a36fc5f7063d130644f808500fe020c41488f104660a4c36f86dd0dc63de43ad873f08160e3c1c988b1098211ec08d82f489830204042844708aa130446f5155895214fa8a9c1f70a8945460c08faea29f08547eb514d824a42228a5c3470ca508be2ce822f1b494526157825e8d9f09dc6d287790d9d2ece0178bb2a28f085412e51458bf6164a8a1c0dd1acd45061bc83aea27f03b40514d6796c2359a467c20f119d131608b84c48d8f01ac07386c6a27b14b421e513b84120a9c1274f43809e3d0a7d7c455099519163018faf0c8944e61bd83fd07dd400619283589c07380c1349000a26f012c2ac8396a26b10b4263851ca267043c80f5131a26208b41188932a26324741198928a25f32ec59990fb1935449e202804501b210441bc9127197a1cac7fb87250e8a0e542518438a24f101402280d9093212741ca8ce90871448e040810303763f22550c499093a127c5505119810201a424081bf0cce32f2880c3790822101402281051e361a0c09e90f59fee0eaa42dc6050a96216c3104f2b85be3caa64ec44507c51b062b78c9c846f1a0c36082369e43191479086229bdb14dc6f650eb898e061286fc2691041434617b8844a10318ac84050af86ca0c02800c2651c2d3f760ca80d5012d3dee14780989e5b1be417a4f118c0e188a759c6211f360bc273cc36b215d39a61078ea09c830a847204e0784660bd437a85629a1f0a847ee4d0ba02a)) (q (ReplayFast.packedGroup 6 0x8c0c28f6d0aa60b8431e824d0fcd18f6274813f109114d630086230f461c1427385350c7a211427488488c7b139c30086230f461c1429a813f118a134c31e88690dbf0d1c36f866f8b62195a31ec6010c7631422a9c86909d221b229ac5f519de1324265816b0b5e195c19488d50a4a04fc41c452585c20c4a126c4a72481051627388f70c4a17d40a288fd049a13c4248c49b1e221ea435087a30de2124408f84ef8fee33bc451887d09ba18ec77d449182c63d6c0f2887d19de1fda126c625028a18042fa824d0c461e8c37888db11fa139c2658491030221bc8129129100d124647b80c3016a01b4011801724a21f9a126c8f711b6149446688070b4244d20a2c6250c0218640a2884511a20b7c40391090b3e19bc17f41458c32190427388f70c4a180424d84f309d213bc126885311c60b7c7888fe90f461e8437886fb05fe1244243814489230d6c29a82a70eaa1244108866506fe0eb4395872f0e621c447e0833d04a2409411885528a6b0a9c036806b0c762bac177833d04ca0824685870e849b23dc2798625093619041ad860100da01ac40686230f421ea437d87550ee2124442b82df05fe3fa42b6824b049a335431d863d15d632b419e803b0e1e404403c815901be14d25a7c5f50bd20b8441c8cef0fb2137c77d480d91ee13a42738487028a01c4036806f1a562124120c24b101905162fa80c3004613242658f9101620634038806d00d62d3c0378d2b018e02d400b80250b6a111469c80a1048235ac6058d1b01be00e414681448c8b15bc32244b58f7e0bdc25a8f10904701b417b8d568c4b44ec487802791ee009c00b82d3104618941d091d291fb23dc47e84f109da2312411c615249e185c0378023002e208c45291090266128c0928cae904701bc03684f124a6489c4868fa5104544ee47b807100de01b448782d30c2a185c92784ad11aa13c4929890d1046092c89d8d30a4a701c403784f10916120c48688230496399a928c12d03fa079408f8c609233246427888d8a49f2114278885ea49b0c1c47a4f55829e05345ba4ced807a3d546764e5f9cbe01e289dc4811a5540de104903722753bc614f8ef0974306f45d0518389c6460a363c1d90d8d383e06b8e0e949b18dc526510180ca4402846c2ab21191aae0db86aaa237099488d4399808e0de42ac846507313d7e2b78f5f0d81492e26b86d4a08345341709040a493185432882bf1edd491e25485428bb318642ec8652a48b03dc811524383f248f2920c11f195948fe1598ed4a47b0d2c1a480cea4770d2432982b3204d151628585449b8337049145239811202342675237883212e442852358bea17dc08c523383ee06ba917c45508b20d528acc0b922b13fc60e581a69ae335c41b04f059e0a2da47f88b32949b18e431d8a4c9cfb190c70f4e118112022c1924c47811a48ba620c1d9064130c66188e7d188e0a3470d4c3198620a241478c40986330c41458e109b3305fc6cc4b7f808a2dfa918c1d106a948be1c28034992748bc6498b3902a631ca917cb7116a605646844b71829a053c5b8522d871a0a1a915cbb71d3609a472b417782ee06a40e481189a0f18346835229865a0d82829cebd1dbe190c771504982f6132a5d2cba516f641247004f21845a40926efc1130bfd2e969148ba49773180c7904a919772377c6ab4a8f951e2a42379ce571c4e09945db4315865a1bcc8298314a45309bc1318b8c91fb23f447584e911b5489e45f849511b548965dd92239d3e09a472d4de19bc22eec0a98d58a4433c5401a812908f12a6675e8e9b06ba3772548ca9109f22a625d2ce4320922e9290fc05d02651fae3f58e4304da2e92437c86f09e221a28bcc4d722f1366622e84ca8fd709ac13a8b8c892f125c3f543438686366290ec2b30ca5486e2d0897a9e4f08cc79352198302133a90bc53f0a8e143c6404f7589f23dd290ac13f1aa93dd62278f74a20b06048f94e7fa20a39fa7d0c617095e3e82909c4af1d1547260fb91c8a3d747ac78e510ba21615723e3c60b027e1b743e3848ea40b481434651eb8f461e843d4874f0eaa1dc48f547bf8c061efa25ac4b50f4148460f4813f1a011d7e24d875ea41f16844e5520da08a10e22f1c2330bc533563048cd4a3f347e4647520b84ca0592904c9a309ae26d28fecf6f23fa14628cdc2332335481e2748ac2a40b05ac0d4520185be4802901c23112f548067c68dc19b820bc28ffc6f10d3d47f67c184351edd47ee2168518a13b01c484e51f985de16646334e8b8c2a3a2a8fbc38b0d2547d68b38562a083049482051f3835206ac02a81328d6f112435b475f8c0e1d7a204c52b081147c621a8518a3df044c83e51ed8c32194a8f5d089091e053429851e989ce0ca47b751e78602352a8f2ca7323c701640d651e1a3aa133a6cdc3251b360c828c5c1252315477e05d851e950713845414f0f89ba29d2785c2df1f0d196632c8723072d3996273865498e307a41b14a71820231c226ac4d514e131c60b78fd50cc529ce0d48e65035929c653984dd09a629c2539ca7309ae2a622f1cc710df20bbc2f485e318a137ee7858dfb0a563c3a8eec4f11e05476e6aa8bb7029e33328ecc4f109da2ac28ebc42d085e45fa8eac42d0a3d474e0358071016a031c22283e4a3a30c84191808b2399473e044808b0645473617382e90069) (ReplayFast.packedGroup 6 0x934037806d00d60c1c4108b4b04ca349a126c13f00da005c0128307047e345a0b3c85705be0184258813f0926184c01388f71e3a3fa43d187a10f520ca437886fb0eaa1a843b8865505fe139c7bb845308a245ac23a831702ce14c429980df09ba21343e6824c862f0774926424d84ca33b2109c07100da34242458de880c3009c030824d11aa084c831824c86231c9c1cb4213892623dc78887a11e3e187406380c30a3e01b41888213096204fc6ab88fd08aa1242188c49311ee031c061851f10be01c403784f117723b3c72c85bf0c8a214c2aa8596842701bc27882130c8d0be60118017095a04ca126c24d11b2018417c8125095a229217cc8f7049a236c03088d9095a229426d86371e162112126c24d00c2009c47b807100de01b417c861305be04fc18882d309e212b445f8449024a368c6358af718de31943a6862b0cca15242b6859312190c4617c813f018e030c28f88f700da24641838d5685f3217447b924f05a5093603088f70046005c099824d095a2462126c2d3121d08463058f7d0c8d018601388f700da01ac0308211049a0be424e91da85f318c446c424d80da01ac25391da8423018406380c30a3e23dc038806d122a0be4108824d122a0be467587a30e9e180c47b8061018e030c28f80b500da01ac18888fd1ad2229426d8c93024a07f45cd8469031a111c18b431180da01ac6bd8bd5029e33ca17cc311049b23dc126849d11a9093648a8061018e030c28f806d00d6093446c82d311fa35a4452812518e6324c06180b500de080c092836719ae4344657424d91ee01c4036821189e22d546bd814f18e901860308914840b120c24085291a0905160c085fd0641018601180170266031c061851f11ee018447e82d3028a236442282050421084e4118e588423046c7ce82130f85081642284a70499051603088fd018e030c28f8145018e030c28f8b5505a623dc05a806f00da081424e8e751af6054c6fc820306d6437c75a420580e201b46ab8edf090a3b3a0a2c023002e3f1c0118017025a23dc24d806d1af62d540a9860b11ee126c0378e7500da35ec0388f01091212d408d80c3016a37e4101819f06b636b40dd8103028a05c435687bf221a2e6c153833a828b126c30584d32365018606380c30a3e45bc46a8b5505a6115426588f700da051410287f50422067c0308d7a840b008c00b8fc6828b2d5424d8455099601b46bd8023002e04b40cf806182a637e2013c8f700c2081424982f90c3a0b4c30a83ed11fa493c0138d690236127446d81452401009e01382f9840a0c4410288d90423127447b420580c20d8c1f6820505a60be442e88f7018602d4036821085f30d8c10282d311b10816030836307da23dc06280c300e201bc10288d90c2a185c1ab924f11a2236c19982f91d7a3bb473086270ad63bda17cc061018602d40118017095a18a409982f88423080c1829210840b12341b188f71232018430c890b0bea0c0c42e88f709d223a427380c5018601c4037806d09de353c72882f704220d4467788b5040a375a277c06f00da122c5898d26891b01841b183ed11ee13c430a885f018602d4036820303d204fc68086291a110fb647b888b05a6185444684f111050d8e03083630c3a180441e830505be46ec23743638c0223dc31187ab0e3e187403080c3016a01bc036806b03d23e341018363060a2da46df8d0104d244b218bc7e719de21a2108c07100da35342458eb6828b220c199884480c323dc312814500c2084418b88db11d6113c78e87a10eaa3ddc42f431787da084406380c300c2147c0a288f70c4a235430e835b0c023c743df8bb90f420aac3aa83171eea123218bc06d062e2122246cf1d0f521dc47cf87a10eaa1e8c37884d3089e1d7c298848f027205347ad907287db1894188c4a711ed084647b8625094e031c06180610a3e051447b86250bea084446d8f1d0f521dc47cf84ee849b01bc0368e7505ee35ea108c6250c3a018430d8211028a180431187bf0f461bc4126832906210936312861d00c2031c061851f028a01b4126833510d20c5e1838826849b093441c4311818e030c030851f0bea13242fb807100de008c00b831f19de04b423d847907a616e42c8424da04a224441687fa84831c142924211828a23dc31288b711aa180422484db23d50186030864d11ee1804312824d0c461ea43b881450186031c28c82110a6a137c26e87de8423192430086230f461bc42fb85f50482133c90c816b10ea1c142f98211062d090605a8017098e3db443a8f5b023602840d640618c02189447b824d0c461e8c38281450bea1b7c03084c9099605ac2d786570652149443a40618c02186431187a90ee21e8437d87a30c7a0ca432587d90a5e14c4071824100c21d7438285f3108a20e4789831107da084613c85bc80c318e43aa86fb0eba1c14378806105be0bec17e87f711a221cc2278f130d1a3d6c8128311091a08441be8417008e0a8489147f782a601c40358bc90ade2f62120c84911c60b7c12082fa8c7b18f43ecc4d309ba225231ec6010c461ea43b885358a620774859424d8c3223dc24d853511a1051647b8625028a09348b845538bea3e442644535818e02d4038806b092632741c7885b1199093625384e70c0214d42a9863d027e1f645a7824c8c7b21143f382df0499154e30085f70186))) (q (q (ReplayFast.packedGroup 6 0x64470240d581162e240448b5d171e0c3c15181bb020602345c98417010e2c5c3208069017a02cc03e84510e561cbc7fb8fd10e221a3c0b7833d01aa06341ad81fb16cd2eae0448b5d037602345c9837d082e122c25c850721ea1d925cfc0c1017e023404590a4900320044894b5f9fee0eb2468c73311a120062cc8617100243b258ec333175d1e9e3d390dd1299164e5dc89130b32185c31786170aca02fc045802b011216647eb85930bf62c741928160963b02fc0158fd7172200645d5808b173e099c58e8fff1a1d2c760458b9f041e02245af8087163a02fc05e828d1c8209ec1868bbc97732ee4481859d103d2ee640b80bf003200ac12d8b9104ce2eae11f8b7c85d700cc01882ea95d7168457542e381d6027a08ec2e3023a0bc2102c32d040a48a25d1c4c71e952e6e3049009230d2e1e828867c93db46dc8d889ec96c717b417740a5a06602925aac1f70a852d3e3948722967f3cdc2284b39828e00bc12d42418b422aea024c049048121be072886e9653396c6ac82f71d812c9e1a3836c962708cc39f4b0f9abe413a57bc2bb17f92bae118873e948703bc0fe4a09886a48fa4f0c5cd22fd275e0e98c408b1f18642e6858e9193275c4648b8693af275c13482651c39275e706826f1c9507ae29581ea938b180c793495b93ae08c44b5492780ba11da48cc109021a132a486c195031e3052485c2a704a923f62b582a71ecd23de5358a43066a2822475c41f22ad23a61b590e291c70a3420089e091ab034c03c48d1836e038c34a487590ea38ac74f82631cb521d643a827104ce390a43ace1504d63802429d23d0ca920be87087f88fe714fc07b85428fdb12ac31647d797c631ec0c88c868cf32fb45f18bef083e08241bc8f5e8b3f166c33c89c88b37167c2cd89be8fab08c411689d08b37166c4e2459f8b3e168456f467995c2167457244718fda20bc1468c22846f010c14782371c1d11663f980ce815707741ad852301aa214c238845908ea151c43a86bb0476059c33c836511a2440c055868504de09c435e81eb036a23a233cc45908ea19e40ee8543011e06ac45a85470fde01741b8839d01f20b5c06282b3055a48842ab85bc8cf3214c22c847510ea19e446a81668d7742ac0af81531aa919e60ee845908ea151c1e7852306b60354429847108b211d40ee85470a8621d435d80430faa0a3407c867902a6055475c8ba28cf319e475c8b468cf30d6c0af8d7d1aaa09cc1b280791ac219e40db88e28fab03543ea87d7012a35d434286bd03d606dc0da8b4d02be358235dc87503ba116423a854708e2214c1ad852311a21aec46a8167015609bc13888e9879e2d5a46ac79d08b11aee06a885308b211d443a805d08e20d6c29181b503d61aec34091031ec6059a468c8d102be054c6a348d191aa2d220b3c8d102be059a055c0d522063efc34280ab11c71af40f548d582aa2eaa468cb8302aa2d0a466c039012923162d0892a916f040c0b8487583ba116423a90850a850896112827e88b3214c0ee887502b612a42a3854308b2324a45ac42d098e3022451c02f20f921d60ee88a310e922a62168c089147214c0ee88a3248e054c29b845902be31ca451c1dd248e14dc22c8b39112b055459344598a6e075c23c8459028d224667a848b19c9223602e812c911708941db488384da15ac6b3447188e211d402e818d10a645cc02e8191031a04b4083888302be055459f488396c6054c67d447188e212a423c447183ba214c0ca8191031a11c42a181871652057c641487f85ca0c4a43ec1d7029521d6254854690e7020c0408c1690df0a7c7dc8ef083b72fac5ed8bdd17c6076c5f2486d829a2fa2429c1dd10a521a61e8854690c70a64168485b9ca20bdc75b485387a20f542a3484980a208fa41ec93b124e092c4ad4827843a0ad47eb482384be03240a54821a38e07240d4480f809e04ca406c0ef0405201e21583870d251fde2b48cf70d9a1e1c2d247f597a20eb43efc00f00263a823ecc273165d1f3615990b51e651f0e8d585c48f37019403382fe8f17142c2654771857a097a3afc12521ad1d7626584cf085a0e141a191d08e7f1cfc2ef910a8e7f203c31046df81ba424c03c468d881e10ea325c11b08f1191e21682868c8b3c5423b463d89ca44d2312c05f188d188e03987eb2445186e2b785691da1165e14d91428a9318347be878a8a6b071c04480f71fc914ce0e380b08a5f018c85044ef9f4e097225ac3fd226d1246349803304b9123620e8cbc891310442428cbc890f03cc03581d921d1114e04582b5019d114620b837d07550be6087873e85a7070c758424186f211941ca421398222c3c1368c00840b090438c4027804e23520b3c1531a41009e030802711ee01c4036885702ce0b7c17c82d3191e3cfc273865508a2081422882d311ee084c295813f06520b4c309807100de01b40358d6d16a634c458082fd1af2121c37e8da90f3616ac6a3856d04d22052228c0c3016a21fa17cc8f710ae127409f82f887db395c17b8ebc85f3059c03683071aa9059e42b806102ce04fc01382d309ce195419488f709d2184c16f82fd0dfa1bc4382874f1b460be425688a9109e009c16984e70ca2195406180b50fc60fb443191c30406436a1f6c3290a4a05ac2d784cc86c740fc262431786523992126c0dd00f1059e42b813f02ce) (ReplayFast.packedGroup 6 0x2be6135826304d22fe45f08b0d13360f745f9499b8ade107c07281df17f222cc58683df21e22fd45ef88970e8a3fdc1d683b106fa13dc2408bf113362fda360c56f083e3fdc80a83ad00261b02459c0e5055209a447547c981c206e44614487882e10445f88bf3011a121a3c3c78717ca22cc6874787886207640358e6b01de2f7c0da8def17b5170e054856904d6343c36687150b851d5e1e28bee8b870ca42b4826b00420a6c3ab85c3083e1054210864117de2fcc5fb81d90f0e001c1078be5056e121c58680790cf61bb480783568f0f15a4135829b04a22be436687870b523e743e4871f202a1bac16883610d9a1e1c2d4815f0f7d230e2b4826b05362bec00688c295f70a6c03388ac902f15a43cf881695f30f145864a5382962f6a500cbf30aca0a6c3cf90cd082210542098bef17f62fdc2e88bdf02a62f6c0eb8a008f3f000c006879e8ba3073421880710aee2fe401085d10f32294c0674aed810a103c8664a538aee2fe40778b0d0b122f8c1358565039a2bb45f58a0117b6294c17b8bed12163f0c36c4aed81de15dc218864f222e0fac529c3bb039a280474783bf161928060a388cb022216124cdc1dd036a06cc5ed892f97ba06bc17c478d8822266c3c68ff7075a0de44978bec93370a7c20885c4929f051c5ed492f9152131c5ee81bb0f8724245ed44f786fa2fc41bc8bed0012003c1bb81df17f20a7c072841100d21a54814874b0e2a421c2e285c70aca15bc5f184f717ee22a4261817317c238cc04e8be489ef039421e829f0a4e190c5fa8beb07aa0aec5868fad0a5e09bc5f041df853e03942088069125e077c778827504d609c45868be317c243c47d98bdf17d606dc3e18e2f001e1a5438a84f68f870a7c3e141df83be09d41358271161a2f8c5f090f11f662f7c1ae8bea83bf159c14f841103be0eb43e1c7310ed213da0efc29f0ace10440ef87c30761077e14f85670822077c3c2c78d0b89077e007829f01ca159c208806915da1e142d484f70e2a1cd434a87410f8210f426e81df09e6126c384492f853e1b9c39a84f6922737bc5ee49098362052a25fc4bf17f2234613390fb17c112fe1e58bef07ae2fb404182a900ce15bc20f83790e022f7c25f8beb07ba0eb44688bf2920715bc1bc841f07651c1e105828920b21496383852491ef14b42938db891cf23dc529832b14790cb647b8333065a2802471c15b02aa31aa470cddd16d2055c68048d382ae05740af8c60851b234c14682891809234e5ff828b1a29232608f8125125d10064648ce708022fca464c40507fa2fc244ec0df189e1a3244dc3791c5d225e208913c912710cc583486b80be0e82433c3fd0d1a20be3a1873707e11a361fe868c902f0aa413690cc8fcb10cc34947dda08a10ea2c9c5931c56396c1328bba8b27164c136826716f5164e7008273171915fe092894e89ab1fac91244d188e2125e6d7826d16c911c6139826716cd03565e980d5167a09a465943fb822a02c206ac0d504d62cba11cc8c907f6205c11c88c907f6205c5bc445fa35a266a1fdc8c904e209cc1338b8a847309ac5bb40c18c0e125a010c02112050246048889b09a6225a048c4d709ba2382010cfed004100b641786dc8043244c04880c1005a008434940d584da09d46544021812203040108087005a00a400c802b0112166422f87d31e9a0fec0b091d107820eec0998367034e164c645823901a9117e1fd845f112602f405980870052006404482030266069c238918322c61f92238c0bd0166080c00c80290266021c04481a7191611c444e82e110d6464c4334471810e02240d3863b15f22bb457d81910fb9117e0488617112600b4014859909a212cc31c88550afe11c4256845f0bfe135416e889d817a02cc1018087011200640148133034e322c7c344d190aa022400c80bf017a0084046802d01160c948e885fd06ae193c26888e688e3185c31640d581aa11c2449c091018200b44898fa10d252156046808b183120fe2fb85fb0b1920c6309813f1fc5188e1708dc08123188c048481f983631e2397cc1f1afe064c64246238c461cbc1804623804202f406080b3017e11643978599017e02cc16c8623103d1cbe03b8021017a030405980bf0b3211640458089239e0d1c80085fb0e5e2e7a40bc26d04ea09cc6ff4801832630823f0c0bf017a01dc1a8472f8bee45122c9c019005204b405e8147010e022441f88930fc204fc62f4471810e02240d3808d193e33642ac847117e103560438e9101a905be5f0855917d90356043808b194232e45f988e319b5024604880b300323d12048c8010b2602f4014801900560354048856b10aa051c40b823f0e5e04fc1338b42812302fc06085db017e00ac12d808d1726105c0438b1701122d740458b8900d202f45ce85670b7a17ec418889d200205bc04980911c0a2e3a06ac0bf0056096c06a88d3173a159c48448d38c8202f40468029011615ac42a872f028e04fc5a38b5116b20a8420b837d0b9646ac717472f8ad6234a06ac0d50ad624220b7c08916ba02f4014810302dd035601480bd017e00ac12d80d502df051c5a240d5817e00ac12d808d17260df420b8087162e02245ae808b1712190403480c1017a040c0dd8bab1732193c5c7830f01aa12145cb816f0a3212cc0ba833d8d5e1cec1fa416f8a6e14e45ca8b6701b2)) (q (ReplayFast.packedGroup 6 0x336e24583b09057072c5f582ab039a2fdc3218421038e2f7404081b101921a5438a882b0b912e865d08be499b33cec5f34cd7816e3b2265cc82701062f922e1c0710042033c73582bb05622f945f18be70106083c65c80dd0b86367a650c2a904da10342188425085617245fb8bf317e2037c57684f50879320e06f852e979b054c5ef4b8989863a325b4cf45161900ae10e8be5006600ac01282a517f62d746a18bf709162fbc2c487e496bb0a646418be696a3209c5f248a3885a2fda415c56504bd1e3e4518fd68e0f2e3c13986799f622f8232fc0f51d5d168e207837b07e1082e2298bdf01c60e8c1ef83d717ea2fb433c88970097012c1bc841100d21d147fb8489197a0eb45ed84810aca2fdc04e81d717ca020c105865f01fa051a229c78f08a62fbc2d3870717f2168c5fa8b8917e60f448788f4702de006c83c8bdb090a26c23c7c5a70e0e1e3c5fc44538b4e1c1c5fc84530f1f43c45f082711b0e2f9a229c7010e0e2fe42d3806b01de1e3c5fb81cd004210c48638be708a62d723c7c82b0f1e15942d38bb904b920ae2d38bb90dc51e3e5fd85a7179a2fac5ed81c10b462fd424184210b4e2f345f58643055617243c787671d0230623fbc2f70d321b3439984852281169e5f1870717f203bc4158bfb0b4e2f9c87d8f4517c2014c13387f68b4f169c5f7870717f209ac87883bf17c21fde0b787f690572f8c3838bf916a22f9c13585a717de20ac5aecbe521e22f84144897a8b4f1c1c5fc826b0b462fd45c48bf307a22fb41bc856b053603bc7a290f1006e2f840b782090b4d168e3838bf907b643c45f983c917c2168c5f74b51856603bc5ce82d88e0f0f2c5f78b5d17f6335c3838b508b47168c5c48b68979b0aec7378f46896b0dec25a482b886603bc035808b10560ae45f580cf1d5e0a9c0e681c717b62fdc17b8e63179a1a747e08ca10412093c1318cd797d21b945f34bcd979a33561e48bf4997300842b5856917de428c5fd4ca1a1e22f8260dc565115a2fcc15a8be5055e2f9c15e8bfb00ca0a5c7db87690b92033406486410c862fdc28f853b0a6e306c5ef48ad856a2f9404182af17ce0af45fd8065052e039420a88ac8023070403282f700161a3c7f090150022095a005c00b001a3b6a1d2c0e5052e0aec15b8be317ca266c57c8be11a1e3d741d24c9f852e0abc1588be317d6083c17b88fb84ae1a6c47d4c9d85320b3614482cc9917054c5ed4c87828e04446ef4c8381ea2f7c0788c7b82a62c3263cc67717f531d60a9894e98c3122c4a74a53858210dc0ee80fb1846294a62fcbf31d1203cc1e08bdf161a31460af8bf4989f10545f94c4183b2193c2dc8d1c984703bc610cbdf183f0f2460dc15517e930661e28bf2982b01ac07880ce982306dc14e87729817020c151868e8ba310442078413082a2fbc5f88bf717f602344038a090ba22f9a5e9c29b05422f9c8698be497173a2407a8411081e104c20a8be717de2fc45fb8bfb0ba2201a3c6c26304120a6c208806901ca10d42178bf717e202143c68bdf037214ac6cf87730ad61d045fc841108720f5c748478d810a10440348b8b1fee1a3c0e181bf0f192e2e1be8b8b075a15ac5fc4b3980d22f9c072826f007a01e43398b3917c60a6c4598bfb086a10bc5fb8bf11dfe1e160e181bf0f092ce65f380e504de00f403c867d0e9619ec37686730e522f4c2b28bd917f610d42178bf717e211442458b3917b52f665f3826f01ca0a7c04e82cd05122f925e9c40d01ca42c45f8842f17f613de27b843c979300f45c74bbd86ca2fa25dcc21517c22eac873497797ca2f845f3828912ed2eae10e8be5045203c45f3828907960efc5fc816f12ef09c44bb4487883a121c5fb470797562f8c14d806907be0f5c5fa8bed06f22fa48788f4717c200dc1ee820904c62fcc20880e50912448c395873117ba3ff47e0824f05ee2fac38383671bc62f925d5cb5d17f60af42bc825b003a3d1a5aec70117b62d745d58be696bb0f5c5f6841f16ba32f43988fc121f62f845dc82af173d2ee65f182a90ade082412b8be905ee0dac7528bea975703bc7a280ef07ae2fb45ae841f00d601445f08bab17c60f7c5fa83dd197a2fcc3958ff701ca3ff43a2843b087a10042938bf7039a10b42298e3317c92eae13189030ade1cc47e08cf6973f411c5cec36b17d12e4e1bc8bec971711445aec3df17ea12145a8c70117b516961ef8bf48b470de420880210b462e2c2ac8be701ca2d442b58be3057a16941d58b5d085e2fc43468ce909692d76077806b1d5e033c5ed81cd234916962ac804b06f21cac39284b517e21ccc33e87310eea2e3c58685a3171610bc5f38b5d0b492e3e06f807896bb159c5fd856b17c60af403787330cfa3fdc010841100d2039436c8b5d161a03bc06781b103961a3c14e8bea96a32d441d64b8b97d2168c15980ef1e75168e5c48bf507aa2fb41bc8bfb03be159c7178be70e6243ec3ba816f0b4618748348be8971316641d1843709260f840298f4696f3039421e4b7787be2fe25b4cbf507aa2fb25aec08517e2020c5f281df0b722fea1d2c28907492d660db81c1037a2f7c3c6cbdb0b822f7227bc41f0f2a42c41d884f717e213cc3c68bf696a346742d24b47a29e2f8257dc37d06f62fbc1df8bec9227020c734478592262f6a360c2a9083e15bc57c86c10f09) (q (ReplayFast.packedGroup 6 0x305486390cf05622f8c5f28beb0ade06dc5af8c0a90572e4c4158bde972710dc070845301ea0f8c29c8b9d040524261598909173e2f7a484c0e1085a0acc60a882b961a054c43e8bda8f1f0ebc21b8bf10802103c21c4767886603841598c1500421d5e1e58bf88dcb0afc2d3c0f120ed14161599022864f057c5ef850517c60c9c57c8be68a0b0de420f8565075a3fdc03484930a0a2f9c06e826f17c23a3c7d98beb104e24246058be48a0b057c82a8bde864f43bc5f44253855e0b5a10fd14917c5078604182892009075e0708297053e30545f341d59f82233a070c0e117e607542098bf703ae33b458641d784a62fbc66a80e117e607542098bf703ae2f6c0e6815517bd07562828bdf043e2c340f08beb03aa0c9c5ed41e1843e2c342828bdf04a62fbc1938bdb0792075c0f08bf6864f094c60f8bee843f14145ef821f01022f740e78c8a843f03845f983af064e087c5f181b10b4e2fe41368ce92199169e1298bef078e2e4a282c0e117e60ebc193821f17c606c42d381c703962c345ee8beb01020a9c866826917d220ac5f386e517f50ebe06f80e30f1d0c9e2b2825317de03845f98327161a114c5ef83bf07922fb45fa852d04a62fbc40380e117e62fc4200837b105e10e2193c327043e33a45f143278aca2e4c1298bef043e2f8c0d883c707762fe45f6826d007e14bc0428cd684a703845f9821f17c6019c0d880cb019210441298bdb03aa073c0eb81c917d62f745fb8bdf054e020429580e30d1e1a443b98ff70e221d043ab8b0d08720ebc2408bf5064e2fec28285650ad6176c5fc864107a62fb401f84010a5e16e41258ba08a0b359c1d6826d06f22fe41e98bec864f1d5c19343af843e2f8c1298bdb03aa2fac15381b1039e2f7404080e117e607245ef80e303ae2fdc03384110d221d9c3478ff70a56032c06483af0a091d5e0708bf30822094c5ed81cf17ba02040d8821f17c6019c0e48bdf01c607545f582a70d221d9c3478ff703ae2fdc06580c911a22fd42408e81075f0ec45e386410aca176c5fd425381c22fcc208821f17c6019c0d8825317ea0ebc5ef80e30eae122c5fb81d903a62fac5ee82a701021a3c7fb81531a032c34468c3df07aa2fe486a8bec8eaf03845f983af17be038c208821f17c6019c0d888d117d607445ee80810eae34043478ff7076134063ab80e117e60ebc5ef88d117d607645fb852b0822038c0a98b0d04a62fd410f8be305520a845fd8be507aa0ec45f68ff70e8a10e42dc84008eaf0ebc5ef8153161a094c5fa821f0eae2f8a468c0e117e60ebc5ef841101c6054c586825317ea087c5f182a700221d5e2b58b76875f03845f98411043e2f8c2d381c7039a072c5868bdd17ee2fac06f848b0f5d094e0708bf30822087c5f1848502aa2f7c2d381c703962c345ee8beb01be1eba070c21f17c6094c5868d0517f203845f388d104a62c342298bdf1a022fd41d7815517b50ebe0708be704a62c341d78d0517f2087c5f181d521f62fac5f082a704121d5c1284d0184a60f6c58643af8d9a1ccc6828bf904a62c3410f8be307b60f141e88bf517de2fb42b59141090212146848bf681c334145fc8253161a114c5ef821f17c606c4135829b01c20f6c1e283d117ea2fbc5f6856b06f21fd4680841d0d9a2fdc39981d7075e12145ed47578ad61d5a684c1d717b5341612983dd161923f61ec8bf484a7094c5fc83d91725094e10f8be31a16341406d8bdf03922f6c0e68bf703962fac68482f704da15ac24588fd0026094a682cd0b043e2f8c13681b11a0a2fbc2b587f519d30a9c5f581cb03aa33a240bc26d0552205a685cced17ee1074684cbef1a0b0f045c94d01815e087c5f1856b083a09545fb81d703b22f6c17b8bea99f716e45f84ced83ae0734674cbcd17b5335e4038bf098f7038406e878f97be114c586421f843e03243c7421f99d2087a474c57d04b5087e10f8bfb064f20ac586421f81923f5c05b801d1e8a087c63d8bda843f085410e8be5043e335c05b8bdf038e072c5ee832717d62fa418788e919d933d6209852e99db2f945f08be7051225aa674c0c91fae02dc8734cd7816e03247eb801d042a3d14586882b17f62f841378cd717cd078605b80c917262c347a2801d03c233667eb8be283c32fd45c98b0d08a62f7c0aa8bdb039e2f7404081a7016e3d140288be100a606c4153820919b22fe40b7826719d23a840f0892899d32e4c58680b717ea3d142298bdf02aa2f6c0e78bdd054e33645fc801f019615942b5869317dd33660af8b0d07ae2fb41e583dd17de2fcc0718ef2905720ac5c9cbf51d1e057c0e48bde90572e4c4158bde972703240a98bdb17261e3c5f14b9399d233645fc815317b60f1c5f780db0362018c0ea8beb0556073c5ee80810d1e3fdc67683d317260eb2676c56f19d920ae6748cd917f203240e481c7039a072c5ed8bdd17ee2fac4158be917c633d406e80df17ce39e45f94cf58f5e122c676c3c717dd33666768bdf039233647474ced82be33645fa4ce98842339c5fb81d71d1d336667380c919b22f8c415878f17b5339e20f841517de33961e08bf299b315a413682a9036233645ed81c917be036c40b4cd9855206c40a98bdf038e07340e58bdd17ee2fac04082f704aa368436480dd0e2242345f3482b82a62f7c5f48065016e032441580dd19b1) (ReplayFast.packedGroup 6 0x2040dd80fd015e3f842428bf509162fdc0329029221a41ac7e88de7061e1b4c0c686ab06b613ac5ef41db822e2fbc5fd841f129a2f6c0dd808100ca02bc07e8031005e16245f38c7b1fae209c83580cd17ca3f44187817509663a3208cc94d022e05ac2cc8119057a20ba08cd235107e16342fc8118822f09e44a68bdb027625345ed827903b62f8c5f482f717d61c3c58686e30d5a159403280af0062006c011802901c21d5c4318be70f2e0d945f9835706a20ebc3208619239a23fc1368bf90ae615dc2ff8bfb022e2f7404090b691ff00a44a68bdb04f20bdc5f580af0d5a1594371870f161a1d5c0708be910c62f9c1b2879717e60ebc4898be51bc62f7404090cc90c71c3c58686e30d5a15940578c7b04d21e7c866475785620adc5f38be518f609a448941db8e1e2c3437186ad04f225345ed8065005e15f412c88271fae2fe45f38be5057631ec13a8beb0382076c7db832b0dda218a387c6ad0aca09e44a68bdb005e114c5ef81b50e1e1d5c5f5470f929a2f6c2298bdf036a1b8c3568023005203841da83c50796308c5f98bf9019e0ebc15f82b105762fec5f388c317c51b8e371870f17d51b8e3718b0d015a1ab42b28279129a2f6c017875785ee2f8c7eb88ad18311c3e3718b0d081a25345ed80230052038461180cf057e2fec386c3c5189d1b8e2068279129a2f6c0118029005e0384747815319ce2f7c5fd86e317c60bdc5f582bf1716033a36bc94d17b6008c01480e10dad1ab601886ad0d251b5e6ba80f917d6431c17b8be28d5b25345ed802f019a103421884250866096c5fb8bf317f62f8c0e183af17b61ab45868e8f102e0f1c5fc4279929a2f6c03280af01fa09e42068431085610945fb8bf117e6070c04283af0d2a3f843a5848317ea0eec3468bec86830d0403c45c384d209341a0c007049d09e64a68bdb0062038436b8beb0e1a02a405681c3036a06ec13c8bf717be2f745f38453022a045c586834117c609a4349870f0b0a2fcc7448bfb0786170c5fc470f815e00c407086930aca161412a8bfb0d9a1d2c38a843d0b92148c588434185760d02386c6d717d625345ed80af004600a43568b0d1d1e054c1dd83c1078e2f7c5f68bf317f22c1c01f83af0ba22f9c13a88590a5d1b5e4a68bdb015e008c0e086ad161a3a3c0a983bb07820f1c5ef8bed17e62fe42e8803f075e09e45f38275103a14ba356c453184109e64a68bdb00ca02bc01886ad055e0ac41568be317d62f940e0808304f21a3c1d78bf307820f147478b0c8d371a6c46746ad929a2f6c011802901c217160678c1501ea160e5e68b0c868300a401180e1019e25345ed802f038606d40dd8bf717be2f7459b81150b06096a0edc1db17ce0d045f18589855e20ba1a0c94d17b607040418065015e0bdc2c4840d086210cc3488bf717f61c4447f41db929a2f6c0e0808300ca02bc01881db17ba17145f886ad17c60bdc36b82790e1e1a3c19d83410e1a103c20c835b0c822f7c5f98bf7098205fc79846d7881a10c42198fb717ee1b5c5fd46ad83b62f7408b8115005e160c35680cd04b51b5e88688fe8d5b076c5ee8115022e160c66a45c583b62f7408b8115006210ac2e28c5117c517162158589929a2f6c0578031041e0bdc13c86d7050109e680a910f119d076e4a68bdb03820ca413c80fd02d61ab40ba84b30b8a16245f181db04d209ac3ab8b0c8b8b10c42158bf709722fc22c4c0af129a2f6c0e0806518be3edc3b480310b122fec66a85650b89317e018840d18be16262c4869298bf2fec20d8f2f17e11ab64a68bdb0382020c03280af0d523f54808869104f62f8c35682bd17f610545f983b9078a0f0c5f68b0d0db22fe2356c40d0062008c01480e1019e1a4c2c48bfb082a317a13dc6ad221a421c3549015041e0bdc13d824f058e1b4a5b4c26916d13356018869298a3160c3494c4197e2159440347b3881a10cc21a842f17de2fdc5f884b90f652f4e070826b04da2f9c60a8b0c8b17008c01480e101a20ebc067842917e5160e2c1858b0bfd2536070814a815f0a5c0178fd7015d20be0178fd6867b25345f840af97c60a845f282a717d62f4c18d833d05522fec07080af17ee0fce3278c4108ba1482057cbe305422f941548bfb0b722fc41538beb17a60c6c5ee830d05362f9c0708029052e0cf460a8b0d00462c1c5ef882f17e602bc07e84b9129a1abc39d83f507e60df47488bef077631425e9cbe3054e2fac1508be5005e0eda19ecbe3054e2fac14b80e117a60d641548bfb085e2fc42198bef06fa10d45fb82a117ca0a9c5f580af01fa0c3418d8bdd09720cf44a64bd38552174c5fd482f85522fec070842917a51e3e249840181c2052c747437b882a10dc5f884010f1e0dec4174c1f80661a4c40387e517e22fec60f8be3043a08842de4c1f810a10c45fb840d075e081c03382a9183e2fe46458b0d08a62f7c650c1b91e69322e2b482a904da0944366874b0e2a328260fc3c707960ef45fa8b0d17da3a44293837b105e1ee247dc2a9091615bc47d4ba18af23eb25cfc41505561a3a5c9cb5917d524262b783ac8f6f057c5ef424d84d20932025cbef121215942b3856f17f22f8c1ef8fcb17ea2f8402587b692132fbc1bc8411075a3fdc3a287b690572fb45f78379082201a404683af01c210b44848bfb17262f7c415806b01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4645ee8023005201d40da81c117be2fac229853906122c345fd817f0f322fcc4598be71daa0da4607417f8a7202e406691171e960d240bf820080eb25345ed84eb17c62fa403a8beb022e2fbc2428bf500162fdc121834104f20e9e8578be684f309a41358278868313ac5f1811917ba02bc01789131bb22f92121c5650ade31e203ac11717de25345ed848517ea13ac5f18065015e0bdc1218bfb07661a3c8358ff7202240542c4856b074e2fe403a83410ae501d62758be3022e2fbc4a68bdb00ca03f4123865d00ea34022c4c94d17b602bc032868f202a3fdc2758be3022e1aac5f7457387be2c32121c24309d62f8c08b8bef129a2f6c03280af0ade15cc3478ff7202a1aaa2b9c11717de13ac5f1856f0b7e002c5fb811917ba008c01480e1010602144838be517e210b426380cf21fa16ec8b2424389d62f8c0058bf702322f7408b8bef01c203341218083010a2f945f882b9098e2fec29085bb0ade4594483424384862f9c05c84eb17c625345ed8065015e006c34790150ae62fec15c8be516d21a622b9c11717de02bc2b78af904a9090e2758be3022e2fbc4a68bdb00ca02bc15982ad17f62f942b780830486233a275c82f09d60abc5f38c7b129a2f6c15d8beb0382306a19ec11917ba045c5f784b3098e24045f84309886a193c88b42d3885a2e8a0bec0230052038406883af019e109c5f9400b805e002c5f18fd917d6002c5f1858917ce31ec4a68bdb038600bc12e8c1b1fad002e4a68bdb00160bdc1848bea80170cf45f3811717de05f45fd856f05a625345ed81c3091602bc07e857300163f82184c33d17ce045c5f7817d17f615bc16984e701c22fa41b2835722fe0c22169c11717de25345ed80fd055a0ac45f28beb05ee1a6c169448780222fac5f48365208d05f619e8be7129a2f6c0e1811717de122c08c8bdd015e03f407082b30b160ecc7f0848705ee2f7c5f5836901ea0d440be81fa890f0cf45f382b30b1625345ed81c3022e2fbc24580af01fa3f840a9886d05ee2c343728bea867b25345ed81c3022e2fbc03280af18f60cf4586845317be121c5fd83b30d2a0554399850791a22fd2243cc7b129a2f6c0e1811717de122c05783f38ade2be413d433d98f625345ed81c3022e2fbc24580af04d209ec2b7856b17f62fe419e83b38106021467d8be4867b25345ed80af03862fa408b8bef091603f47f081531d1e0bdc5ef908117d509ee5e887df0765046608b8bef129a2f6c03280af010206ec2438be7067a31ec2b2811917ee107434a873319b5046608c8beb0052121c5f3827b004603843568bfb02d6045c5f780310036193c1f984170dc62fc21f9c6ad17f604645f5864f0052121c5f3827b0046038463d83f3019e25345ed81bb0102019405780fd20d63f441ac830d02ea12cc87e427996ee2c3208cc48717ce04645f1894d17b60bdc13c44878d5a2fec4a68bdb004600a407082b30b1617141f9c6ad17f625345ed81bb0102045c5f78065015e103421784350d2a2fc45fb873307e50cf63568bfb129a2f6c0dd8081022e2fbc03280af17ce31ec38786950e660cf4217843517e22fdc1f9c37d09160eaa19ecbe718f625345ed81bb015e0204032870f0d2a1dac08c8be3090e0bdc5f5827b0d5a2fec0b580310036008c01480e107e62fdc19e86d3022e2fbc4a68bdb09161ab45fd81bb0c82141c25c85af17e10cf608b8bef129a2f6c070816b0d5a2fec5f3827b090e04645f182f717d60fcc5fb848b18f606ec057808100ca1c3c34a876b20d63f4407e833d0c82141c25c8cfa867b03841ac85b9061a0cf21f9c029004600c400d864f06b247341f983248e1f25345ed811917c6121c17b8beb17ce09ec3568bfb02d6045c5f780310036008c01480e1083a105c5fb8bf10c9e1b8e2dc86d386b24734800448797ce09ec08b8bef129a2f6c011802901c209e45f586e3081a104424386d3019d1b8e5f3827917d631ec3568bfb129a2f6c0dd8081022e2fbc05780fd1fc2122c19fc67717ed09e613d8c7b0d5a2fec08c8be3129a2f6c0dd8081022e2fbc03280af004600a407086e320d640a43d782790e6e4434245848517ca2fdc5fa87b3019e16e45f8837d07ea12cc87e85190c8214e419f835d17bd1b8e08b8bef129a2f6c011802901c2103420880cf17e603cc369ce890b0509ee63d86ad17f604645f1894d17b606ec08b8bef015e03f407080cd057e0ae45f58be505ee0c3c13d827902ea10742598bf70baa1482356c11917c6045c5f786e30da6033408b8bef02322f8c2b7894d17b606ec07e80e1055a0ac45f28beb041e327c18782f711f612143d686ad17ee2fd436283af1fa22fcc6f681748da7045c5f7811917c615bc4a68bdb01fa008c01480e10da603441d78c7b0ae6033c5f98be705ee109c2118beb17d22fdc5f88365211e1e9a369c11717de04645f186d30dc71b045f346d3929a2f6c08c8be30d5a2fa417b8beb022e2fbc20f81bb015e020403290290ed215bc070836506ae19042e546ad822e2fbc20f894d17b606ec057808100ca1a5439990291f8204645f1856f0d572ea412b4573822e2fbc4a68bdb01fa008c01480e101a20ebc0678bf3084e108c5fb872d17e1046608c84eb805e097208cc02f1fb204620edc64f21f904665f5811917f215e42ba81da84f3045c5f7894d17b6) (ReplayFast.packedGroup 6 0x9ac107816f0aca0944129d0150dd61ed20b7c45317be012c5fd82bf17d606dc15c8be501061d9c5f384eb17f20af45f1826b00ce0a5c63d83c517e61ed43738773081e2fc41c387e4809713ac5fc802100d6002c02585690ace2f8c5f783c517e60ebc20a816f17c2014410a803506ee0e0c1c38bed10ce2fc20b7c4eb17f2012c2b38bef0ad22f8c2b2816f01722eac12d416f89d62fe402585650ace2fbc1e28bf3082a0ebc2b48be3013a2f94152802108a62f7c07083bf07922fb45fa852d087a0dec3a4842b0dda431c5f382710599012e0258bf304ae2fbc20f83d117da0de41d687311f8205bc5f182a904a603cc3608be71d722f9468784bf17d22f6c17b8beb0562169a129c0f309d62fe412a88cf04d62f940ebceb917cd05be0b7809d17ca13ac5fc9149228e2f9c5f08271051225e20b7c25717de107c275804b17e60f445f68379075a3fdc03485bf08a62f7c00580e10b2205bc0a38bdb1f62209c7d981b517ce2f945f58c7b181505be2df84eb04ae164441384eb17f2012c5f983d102de03cc12989768097075c5fa825717de13ac5fc81df17ce0ebc2298bdf07aa2fb419e804b1fee2fdc3a2882b04f5075e19d890704ae2fbc2758bf9075e107c034802108a62f7c44b87450e963fdc1d683b106fa12042428bf117ee2f6c1d9842d03ae1a5219dc25717de13ac5fc81df17ce03c41d7841f0b7e00842298bdf01c21644863833b17da0f545fa88970e8a3fdc1d683b106fa12044518bf08677095c5f785bf09d616445fc802101c2077c5f380f1218e0ebc2298bdf067a012c7fb8bf70e8a10b413dc68d17e1095e12b83b504ae10945f9845317be10c45fb852b15b20f242a0425789d62fe413d825717ce09ac1388be317c20854424425784f613ac5fc802103ae114c5ef806b01c203c48678c15218e2f941588be30106083c25f8beb00ce2f6c0db83c505ee2fcc12b83af202a2e7a13dc4eb17f20084070827b17c60cec5f380f1218d0cee13d8be31772114c5ef8fd917d606dc1ae83c517e610545f9881d103221ba13dc4eb17f200840eb845317be09ec5fb81b907ea2fac2838be718f60cec3da450784f62fdc2298bdf037210842758bf90042075c03580e101e2433c5f28913075e30621fac42109d62fe4010845317be03843e48be70562305213dc4eb17f200840eb845317be09ec05681b703662fac3c38bdc84f713ac5fc827b17ce31ec38688c28677019c2758bf9004201ac00586eb0dce40545e7825119ee2fc41038be1070e014401a427b89d62fe401081d700d6038407890cf182a2f941588beb06760bdc13d433b9a1e1b2438886c50e6e0cec1ad82d48677002c070906f06762f7418683550966131c5f8841b15f60fd2282c29b082215ac5bc87451fee405462e44eb88a62f7c4a68bdb02aa1692243c42f056630521d9cbdf037206cc4978bf6874b114c5ef800b0a560d068418bf6867b104485f421d88a62f7c208843517ee14ac5bc420b97de2f8c19e8be1043a2fec45981df161a082c5fc433d853601a41d7840d001603844cd8bfb085e10d45f88bf7010a0df43c2868f1fee31841d5427b929a2f6a10ec2c1019a03843c68b39161907865fd843517ee01a41d7840d042a08745f08be505321e140f0427997ce31ec12d8215043a2f845f282711fdd090e60f88e883ab10c40ea869284030ebc15d82b5057a2fac5f28bfb0382020c5cf41d5875e0ddc1c1838717da2fc4207886682ff10dc1348c7b140105f614f8c7b228e2f8c57c88ea82872fe447e8bf907ba2c343db83d917ea114c08cc78f1619045e5ce8bde815f2c344a680a981b62f7c63d8be7075e2fcc0708be906d64034747407583723bfa008c0f90a09002e018811717de04645ee800b081a107420b8bf717e2131c143400b8016050c5ef400b822e2fbc2758be30052008c0548bfb00162fdc5048be702fe114c58685970aca25345ed80af00ca01d4008817d076642540e0867717d505fe0548bfb09d62f8c0058bf7004600a40a18bdf08a62824586826917cd050e00880a917f60ecc0058bf702fa13ac5f1811717de25345ed8065015e06d40a9868f161a05547fb8506815325345ed801b01522f9c0a18bdf02a63dac58641438022002c5fb80a917ce01d44a68bdb09d62f8c0be80af022e2fbc2b784868153045c5f784eb17c615bc0058bf7002205f403a894d17b602bc011802915f209ec0da8bdf08a61e6458688b317e5004603a84eb17c6045c5f7894d17b602bc0bf80a904022fec2b7801117d60ac415b8be717ca2be41d28d0f17e61b343998f0912062fc428d8bec8153033403a84eb17c6002c5fb811717de25345ed80fd01520ebc63d8bf317ce1b5c15982ad02862fec5f2869d0ade0752100c07509d62f8c4a68bdb015e03f415f82b917d62f940e082f71f3105fe03a84eb17c6002c5fb811917ba25345ed80af01fa131c5f8808502fe08045fd82bf17d6070485e420182322f740058bf7098e2fc4259807509d62f8c08b8bef0ade3dca0bfc0cd00ea002c5fb894d17b603f405483af18f62fcc5f386d702861a5c39b833c80eb13ac5f1800b17ee045c5f7894d17b603842428bf500ea0ebc63d817d17e62f9c06685370dae0acc156851917f62f942b788cf115e0cf203ac11717de25345ed848517ea13ac5f1800b17ee)) (q (ReplayFast.packedGroup 6 0x7140de8bdf0c820cdc5fb8bdd0a76147414087930966004c5788bf0843b0a5c15e8bfb056a2f9415d8beb00562c3463d841f083610845f78bf117ee0f0c1dc8bf917da1b64339867b0dda1ed41688bdf06b614ec260818d1c320b4c5ee41df807a09bc03c867b0dda3272057c02b161a09bc5f082151c8d02a603780e101522fcc7f38bf103be02bc5f741df81522fcc03780e1084a033c01083c317f102be0548bf300de03840578bf7084e033c0108142815f02a45f9806f0286012c0158b0d01c20084067842917f6159c14f87850cc102a6037804b058203840548bf90042033c13c8bf9015e0ed45f740af8096077c2e78bfa8153012c0158b0d01522fbc05785650af22fec08b81e104de2d1a0f0c02b161a2e3c0ebc037007a2f8410a823c822f10440158b0d18f619cc33e87290e9613da057c0a917de012c160802b161a03847d68be1007a09bc5c7867b0dda2f6412d81e110e102a62be824280972f9c0548bf9009602bc5f1857d229102be08b8bf317ce012c03880e1043a02bc20a840f17f62fc4159808d019d02be10e8be917ce012c03880e1015e2fec15990e3019e05841b291ce815f2f9c05781d717ca0a8408b8bf3075e00ac5868063043e020c3479015119e40a484386950e2a083c16b82b10b960a0419a8bea843f2fa45f38dcd172508768618be682df00fc44e4117822e2f9a025c0a90286430c5f780af01c22fcc10e8bf1043e2f9404590cf218e2f8c129806d17b600ac586804b0f7a0a9c0b7404b836a0704025421f97de02bc0158b0d17e608745f88289054a2f8c150821f0f861ef2152d0c301c201bc1578458851308745f88bef17e60a2481e8be2851302bc0158b0d05421ef46da8b92843b2fbc5f9841100562c341d790c300c6002c070808d218e2f8c10e825317ca0b6487182b117f62fac5c98c0b202a1eb412bc2f7129d094e07090bb219d087e208802b161a0ebc0318be906ca2fac5c982f718164054467421d80562c3400580e117d20dac104416f977a2faa08bc0a90285012e0258bea815f02bc5f1811721c62fec2b7816f17dd082663a8bde82df02a45fc811721c62fec1e183c7077a2fb45fa8565100e2fcc070837b0a4614b41018bde822f02bc5f18ec917f615bc5f780a917f200ac58683c717ea057c08b4119878e2fd40158118815f15948a440a98152159410f80a9004203842b4856b17f62fbc159909c81532fa405780a9018a41da054c02b161a01bc5f1826d00e22fbc03680a9001603845f582a71d1e359c2088c7517d22fcc5ef836b201902be0158b0d015e09b4139867917c502be0b78bfb00562c340708209015e2f8a104c209004200ac586800b01c2431c1da8bef1f622f8410e814701510826104821e843b00ac586803d081a002c0708b6f00f22fc4339842d0e522fdc63083b0841305bc5fd802b161a0384057c2a90412433c5f280af1a1e3f4c339821d17de107c6b3421d80562c3403c803f129a2fb41dd8e8e84130aa4010802b161a0384066840d043a359c5f78797086210ac5f98bf717e22bb464581bf038a083c5ee8beb17ca0c6c756820917c1087601580ae82df00840158b0d01c200441598bf3019e0ebc2068433085e10d45f78bf117ee42c40428ff7043a094c5b7803d17c23f2c5f185d302dd094e0158b0d04da09cc5f18fcb17c10876070802100222fcc0158b0d085e2fc42198bef21621ccc33e8ff7010a10d45fb840d075e0acc2eb816f17c61c1c0158b0d007a19e20b7c02b161a002c0708e9d17d631d41ab804b86d22f7a015c2570aca00ac02582a517cd012e01582570aca05bc5f7804b17f613ac5fc802100d6002c070821d17e610a41e880cf17da0af415c82bf17c62f945f583db04d62fd43fb894e843b00ac12b856502de2fbc0258bfb09d62fe4010806b01c2104412982bd019e10bc10e8bf10e8a0df45af402b89d62fe405c80f117ce0a245f1802b04e22d1a015c25700962fec1448be30b0e1604070802b190e2f6a015c28917c603c45f380f317e605bc5f7841101a2095c2b2806908a62f7c035800b036a0b345bc87450e921d047fb86ed075a0cf41d887b5001e0df45f68beb0ee62fc4029802b188d0b3612b804b17f603cc5f980f117ce034405d856502de2fbc2298bdf01c2148c2958bf7059a0a7419dd04317d50b360da841100d20b343948773001e0eb2166c6e703d20b42144c16f17de13ac5fc80f317e610440788be701a202ec05c82570aca00842298bdf17a60a6c166850484af05bc5f784eb17f200842298bdf04ae2f8c2b58289017202ec06880f101e62f4c5f38bf30a0a0a6c20882cd874a22143fa428982de2fbc2758bf904ae2f8c2b5804b17f600842298bdf00d60384129828917cd094e5f1816f00962fec2758bf9004201ac070826b04a6033c214820b17e5094e2758bf904d605bc5f7856b00962fec2298bdf05720afc5f28beb04a6343a152c16f17de012c5fd84eb17f200842298bdf00d60384144c0110566121c5f980cf17e20ebc208843506fa2fdc1d6852b1fee1d1421c8e9104f7014c7a2425780961dc45fd4255806a0e0c1c3827b17d905be0258bfb0ece2f9c0b780f317e6114c5ef80e114a50946028906c82df012c5fd876717ce10cc2758bf90042114c5ef806b01c2033c14b82bd05720afc5f18be517d6) (ReplayFast.packedGroup 6 0xa5604984e51e4a0a52130c5cd04c216f2146c33f051a300a25fc0f50405125e2728f50892b04fc17f4257827e095a238c285044d119e8cb8da488b336fc693815317190dee1bd865485f71c5c17d44538c1240d220dc34706f6470a200c23108011066208843a88031b6c31f877d0df21002206c2330ef21bc4200cb630ab90fd609289e284a701a41294119892a04621f9ce011c3e0bdc68b43b38356193c0ec82bf086a14840c08358875f054c0aa8b22874f047c0928942874b15e43b843878c32143c2eb865086f70dbc1b68a090ca50dde5e283ff17850d063ed8d64867f023c1468d13051e34da19dc0b91d550cde08f857e814703a405143278c321952169c6cb0ca90a1e79783e308460a1a166c2a704ca320a15cc4191d090ad60658f8e854b2e3c2088bac851306ac02a81a885031b542f2855a830b04240c242798212071c0c24257823e058c8ff884e84ab143482442539136107c333424f86360a4a121c243049e125c129852b1701094e705826d1709093e238827304ce2e642958b948487090c6dd8e3d0a5638e2121c243049e09946e2852b1ced093e5ba852b17ad090e80d8e72847b00c400f812c843f049408f8950843b02342168ec2842f047c4b2421580ca01a4637420f95422adc55084a3152d082e6a98ccb029e2ed2104cac723b22b42100c1c7148507860e991fa83bf074c1aa41d7a3b6075c635815d1695075e0ab81511665075635d88e082ff0b7c920417d85221ba417741439ea246e208cc44907261384233411799de48644eb91d481c3076428f40af882607143b940ad857e3ba2054c1311e09012e20980d907fe12e40b886af1faa1cec34283ef0012025a015c1d11fe1003607190ac80170014003c0eb1d7100160058be3129a2f6c003800516ba2d42005cbe9000e0a9c5f5829b074d001e00280b5000e002c2e88e88801700ac4a6858317b5001e003894d17b600ac586815317d240b45ef4007929a2f6c002802b161a001c5f380f51799001e00280d100562c34031894d17b62fac0e0800b0d1e40543b98673000e2f8c17b85c2800f00ac58681d7129a2f6c5f581c100562c34031800501a2002c3b986730172453c0038be080172fac4a68bdb000a02e405a800b010602140068be517e2012c5f082170c4a2fb405680a90ce63f4c057914f17c502be17b824e815b001405c802b161a09a466c40a9800a00ac586800b01c202fc7448208809725345ed8beb00562c341378cb917c60bdc3ff400780562c34137800501a201e2002c00517de001c02584310f0a2fda025c007000a2fbc03880a917c6012c0158b0d01c225345ed81c1038606d45f58bf717be39ac5f280af1d1e1eec29c90e4800f001c0028bef009602a45f1829b00562c341348c7b015a2fb401f852f0f3e021462040ad822e2f940458007000a2fbc038804b01522f8c14d802b161a09a463d806301c202b4347808517e210ac06782b917f604642b2879e823300145f780a917c60ef4483856917f1045e003804b01522f8c14d802b161a31ec03180830d1e02b60158b0d009602a45f18269015a2fcc80880bf17da00145f783bb080102fe01f8b8e815b00145f7802b161a0f04200400780562c344a68e8f000a2fbc672802b161a02b40028bef009602a45f1840f17e205fc40340058016038400380ad000902be00580e10276253a003c0a917c6001c5f980af00562c340258269053631ec6b34005828e0012057c56b028500160038bf3009602a45f1829b00562c341348c7b01c22f6c0578565017e2fec0a184291ace198420e8bf117ee160c29d8117067609a417b890b0d923f4c7a98673118e00141264117800e2fcc29d848505a62fd40d686a6817f00ac586804b01522f8c14d826918f623aa057cbdb009602a45f1829b00562c341348c7b015e2fec2b7841f07e6241c09f8da0815f001c5f9804b01522f8c14d802b161a09a40a1856b0cc22fc42dc8be51a1e3f4c33986d91d1e0f345f640078746012c0548be3053600ac586826918f60384459820b08222fec6b38565015e2f9404582b9019e01b45ed80bf0f96018c347852f212a4054003813f049d02fe0e0811717d502be0548be300562c3402582690536104463d8d670aca22cc5fd83a30416002c0578beb057e02fc08b8bdb213602245ee81bf0681045e0e1833e817f02a45f1820f010610440158b0d00960a6c1348c7b00c6002c070868f212a4054127813f129d02be0548be3041e020c208802b161a012c14d826918f6018c00580e116b21a3c80a8257049d02a605482bd17f6012c0be8bf3082a0ad45f2808305762fac14b80bf00de31ec0158b0d001603840ef8be1042a02bc08b8bef02322fdc0ea8565028e2f6c0e088ac823300ac58680630016071467a8773006e1d0412a4117822e15948a34117822e0782057c02b161a012c13a8bf902322fbc0578bed00562c340258c7b01520ad45f281df17c205f45f98379228e00ac5868063001603842b28795028e3fdc1008bda82fb02a415a8be5057a2fec0258c7b00562c340ef8be1043a09d45fc8be907860f641e78bef17ea2fb4193817c843b0a5c15e8bfb056a2f9415d8beb019a31ec0158b0d0016038410e821f0dce1ed41688bdf06b6403483c8e8e843f020c63d802b161a018c07090190e421cd43b98c110b8e))) (q (q (ReplayFast.packedGroup 6 0x1cbc1f68d548e5f0314061862306ae221c24f806d00d6236c58e833302ae3532311c0c3016a07ec036806b040612a40eb819f02360774443885f0c06188c41c8d9b05ba32b424f88448e5b01b40358023002e04cc45f81d71e0a124c0ee8c9110811c5623a921e8e1b01c4037806d0e191c4630b86308e0f1c1c79f870f895e009a383c0c50e0e16ac44380c306ae01bc42b8915120a206c1998da68e1b216c6ae47079e82352c03045519c4238042b78e2c8a9f153c2a846eb84de2e5a374c3411ac10a1614283248dcf01748f142258bfe0c74112441b868e473c20d46e58c0e1824422437ba47a0dea371c6050c12263236bc87d20263dba369cff305fd17261ff840a8b17162c40f45c192ae254c27c895e8b171cbc0ca818f182513ee6fe852d1e190d66328835889ef10140228379067a2d3c1cb44f380fe021460e44b5898610b4916441f93f60b1c53743b1883e0ec221ec2c713f1026620783ff0872411404c443b895211f2215c48509063a9a1a0c3410916120c77643419dde121477a42d180d2107c7fc42bd81c63282152c7db068230342028d6e8543194c290429b882a10f2126c547039a14fa06fc6550a8613dc29f407594660f8a01fc4dd235d00f631b863b14ad003e0ab8dc28017022c4144003801e333c665800b0006172400183cb19a201cc01e826b04ce44ba01ec00307923334293841308721d2437687450e4e1d041df8cc507963344033803f19760a6c168835b017e31fc03a807f007a001203ac067082602fc63f80af00ea330c6f18cb4817f020480b403f804201c42098067007e02fc63f81bf0ee60a9c1548cc31126334a05fc03f01de01c420981c700ea32d412890cf193610ac25a8cc880eb019c150877303861704635403f80fe02040028c7f007b0134476400388262ccc06f8003078e0eec6688cc504da39ec05f4003800632ec07a8b3301be104c6668527087200f43a287411936404401f80750b7e401c002407581ea2ccc06f807100ce09b466882bd19a60aa45e781d70ee633240e480830856433c65a403f8362070c0df8c6b1bd631fa001cb3301be104c0338269053600fc3a287412022093405f8003198a1dcc1dd81bf18fe37bc0eb403f882610ea005cccb0826019c66380751666037c2c5800b197609a414d88b31106334c66883d3198a0de401f80bf054a31b4339901109e63bfc34e86d31991002e06f841301ea1b8c21c852309f61b5c7fb800b1d3a1e44661400b810601fc0058cb489f7148c07a8067091613cc2748c6b20f6072427d80fd021e07f46618c7f031a0a9c0408fcc8dc7019c3a287430e823fdc39b86d7091631ac83d8029021e31fc04081bf0ee60a5c154865f19a610bc91b8cc88daf32f41d88cc50ad60f4c668458b9666037c2098ccd0902149c79c843918da1d141348ff719762f1c2288cd31992075c159808d085e197a03accc71996104c03a872b1fee1c943a2858b199a149c21c85c981b243cc002458b80e60f541ef8cc519a20de489b87c1225d01d620985c8801f333c6658413191a3f7407184390e8a1d0c80887370d02003c15082a9196a334c03a858b198d17262e48cc5067a12342b58ccd07be33422e4c3d507ae333466884811cd9162e2dc8cc906fa0fc201ec03d04ca31b203ac2a919a60a9c661829b19760a8465a8297191a01c421980751666172463f831b0b163ab40758c9b000a09942df45c996660a8465a808b054e330c14d8cbb052e3234782909b01d62734002407581160f240788ccd2136238a007cccb1fba333c2098c8d01c610e43a087490ed21d147fb81b900ce01d43b98cc9010601fc040800f196a001463f86d719a62424663807108561b8c66888170ad22ccc2e480e70b1644e2371c3cb078e2ccc0af8ccc8daf020c369c5b9196901d620780e300ea425a15ec6d319760af41e58b328da715dc2198f330b5a0f1c79f42bd857a09a465546cd83a20c641fd42bd857a09d41378cd11742326a2afc54b0462157a365d1a915ad1b261a3831e8d8b1b146fb85271bf51b162948dfa8d833b9c30d8e5a8b6717e42d984ce8d5b10548ad46ab8ca6282432a469d81060a64347469ba2fa0bc234cc08300fe30f234bc481090635722afc59d0abd0bee17d8360862f1db438c81e9062e3e32346ce271d36098c72b4317862e14c233bc0d90ced19e60e582d28cef0ffc2078f1a8ccf1fcc0fd85428cc332547aa8d0c8cbb291c093894085470a9c1518e3e8cb7044480f42618aaa098227bc0f709ed196607188968bcb073484c45d789be30ba2e8c2691df9105e20b88508b9f0ff42d145cb882232f22e3c431222d121e04684868b8b072480645c3810e43222c7c5550b1d16fe01c88d48b77108c6bb448d8902123213cc19f04f1073e03f88728317073c0c545a78c6e407228ac15116e10d3e28a834e83c3131c0f045a580b63e4a2cbc12d026201746c64591851623322c5c1d11cd516260e290d88b0f12ac29f42bb8576097a2c1c4dd072612845874581865614722bfc3291f0915462a585510cb115e67b88f108ae70fac6f983e88abb16ac3e94541839a41c228fc1e90946196a28ec2e51f09146e25584788227041c08984788a0f232c7e284788a0b36ac67c44f7885202b2275c49f242913063bc855c867f0cfc067851510a50cfe28985d30ca1) (ReplayFast.packedGroup 6 0x152438284e70e1e21fa396c13f09f21522387c16b1f5d14160fb87ef0a0a2d52386cd611782054c6f2425783ca127412b47079232165a372c0bb019607ea364c05905b51aee0f981ed1e96000c0c083228d57059c3558db702ae33f2355c16716c90b26164836e8bc30da42f04017802e2c841fe8405163d1a8669e8d1704de2d2a322c7e10af118961838cf88c470d540d545f189563a2a06fc61501be45fa2f2cdef1041027e1a391c323e2194a005c50b013d000e001800a86f7000c1bd441b8006106a06fc00301bd169600185a48bc3000c35545b780064742282c0030a090cfe001833e843b000c10e459580063f9a2c3c0030c4900460018010815b000c0564583800619122bcc003247915b600192428ab7000c922455380061d7229ac0030a6912ee0018a088687000c1a1446b80064882226c00323990ebe0018ed486ff000c5df437780063202067c003019d0c9e0018f22806b000c01a42a79f464532150c003242d0a364488c7680f701ec266422f89c20e4c2c185df0bc220ec2ad42138462152c16f919922b9075e37a822e83ab15542e685bc828b051490c41898a1617e42f984c90b6e030a099c8f10b6a237a063c2e902590316001850b18d2037c061c50b0ca102d60018347239e106c59391cb0bee3b5414186c8813f154c8e140718a16150a037c5cd109501b631c84ba80d7071c0cf81fa804f0c6c0c4402381ea446200bc3771635000e001802700de01b40358023002e027c09681f7016a44ac05a80270006005c011809f025a07dc1d780710186206a038c07100d605540ab848516d9030e01380170046000c04f812d03ee15b4416900b00da01ac0b38cfc816b031410985ab000615b401380170046027c09681f71bea0ebc5aa84e70a8e084c03683cf1912111c05a87fd102a412c40882df0c26152c2478b010be102d62b680270006005c01181d5013e04b40fb8df5201601ac883882d1705027e146800303aa01b42b6806b19260d9c01380c50266030c0fb847d0426075c6b486272016031c05a8017079e027c2c382a10b6230c4419428d804e04cc2b6847d1ad203140ea82130c4e000c80580c7018602d40368017079e161c2a3836b03ee0d9c04f82a10b620a34477900b00da01ac1bf82a7105a447a099c2130ada03140138023002e04cc19388ef075e12642d5844c875f009c0628fa122110c9e00b8003004604cc2b68027201601b40358c9303ae07dc3f18c73054e412a109c56d018a009c01180170c5a185c1098133089a15e4884812508d5084e062856d000618b42fa8027201601bc036806b0046005c23b8479025a07dc2a3881b064e0ea405583af042515e62b68003004e402c037806d00d6008c00b8461093204cc64981d703ee08e43f1904b18e507562b681d5004d15b638780c4851b1fec825828c872b0de41ca41d7800601b403581d706d6324a268c229109911fe7668e570ade3b8a062c0c5103511be71d8bd504ca39d2225c30706e503160628026854f01bc03582a708962cbc1318b30889709941378ca8818b031442b42a780de01ac64b8b2d04d2326209dcca91662099464c40c5860e031405a806f00da01ac0ea84a9089604ec15388d88897008c00b8539026623d209dc4931e2e12a406280b500de01b4035813b054f04fc6938b4b04d20b5c69e413b8f521a843d1874f0a4601c403688a5089611bc09d82a71a9e0bdc23f413b8276355c0dc816288df000c036806b0236048478281f70fcd0a9e291800300da01ac0118017054e333c2378a9088ff000c5d8870d06d23a52225c07100de01b40358d271ca22e3472c813b029e0a9e20e82a683ab000c00b806d00d6075c011844b03a911be0fb812e889b34d4452844d108111ae03788ef195d1136001806f00da008c00b813f1a6223bc225806f00da01ac09f90ff1689112e0fb812c87db2d141318b4286ff05740ab826518c50d861328d2486831fb425585f508f10c9e037806b059b13446dd8b7504ca3712001c3010005082e081820a854f112c28087651fee32f41d5844d08d5082e259817084070b7c8c541238c72492a030c3411ac5009624d857880071c1c061807100da01ac0118017004a118409981d71e0a11bc8068539000623640928c6b198e122c667400380da01ac00b802308c204cc0eb8f050a72124c0378125106e32ac2708002804b221c061807100de01b40358023002e009403081330f9e075c782849303ba403410588a51e3a1e8c3d586f10e3e0d84420884f109a04fc19881231a9e2d2c6938411059901860128061110e030c05a806d00d6080c0ea81d70d7607ec08d81a5033e06341538609016a221c038806b05be213c75986f10b321c641f483610bca0ca4193859a854f01b403581d702361aec153830d0dca211424f8d55189a367483385951cfe440a153c2a71eb620e2153c6f90f563c7442240258e0e22f401282038952009a012c70711b2217406180b500da01ac0ea81fb03ae067c0d2811b0e0e1f44443807100de005c01282df109e184c09f86ef15fa353c5a58d271aaa301c37d847f0902034c01c8f850cca355c19482a706560cc41bf856d0bca0b4443d8d531ab60c8c20887bd0b7208fc1668e2280c31c1c487888700da01ac396820303aa12a40304203818a030c05a806f00da080c254862306ae)) (q (ReplayFast.packedGroup 6 0x24c30f8c330926028a05ac0c1068e18741838b27083643142fb80b50cdd19162e691ec894b28dc4f884a50c3d18f61a386570a1e0c1c05a457f8fde1cc43c344a789ca24aa060c57f0182125e9078ae2818318dc30180c10b42125c43f91b50f4d125e2d0861d0f4e269c8da84e109ca1ecc3e1892a8183030425386f51e0e125c26e89a4892f33ac37a8f070f46137437888a2818318dc30e84970f8618f44d589a5018226c231ec22d0f4e129442644978c6e125c4c587ad10a2427a24bc7a712c22a1c24b91b88c07486c4f8457f8afe180c31e88ad138a18dc4ba896f0c8a25a231ec57f15d6180e30188a51159180e31e902b0f461bc430188a313bd180e81587a30de2180c31b87e713da461c51746f593da2134517457f8afe1bd4456861d0f86227237ac7a9135e25fc4e189a913260e4c44b86f510051ea631b902b0f461ea44e2896f12e2138438547a9934a22bc4d5463d947221bc4fa457f8afe2b8c58989fa8aff20e430e87c30afe27143d4457f95d640ac3d086fb0c3a27444ef82df0c7a07dc18389e50afe0dba31ec63d126520e645989c520561e8c3789135237220e2459caeb13c6277c457c4e1226922b64bf8b13138522964dc89a509ba44d2451d1b91421227681587a30de21ea4206891d166a25a244dc2bb0b251ea681587a30de244d43d48b35233d225e4bf91891385224e183836c910f22141a18886912308b470a409981b202623fec7fd0a8d215e2548856910f48c43b3c7670c4522160fb88248f97329c660826f1679188e0fb87cb0c4520ce1e988329107262426e898290ff26ec26e89a690f70c1c78243cf879e0f4c29f484b8a16212a30fc6090c3e46e22c4c6210f461bc48dc91bd0b1217a481a4873860e164a438ce27176e09bc74d486f845a2e6a436c49d234110f621e89c890d301bc25a81d48147028c89f854690cf014c7a3886890c710a4213865690bf024c4fc485d9c062e441318ba6887b10f4536459b8b32163c2cd485b8baa174c0674853a2920dc2425d1530886110414d90270cae175416b47858c321734037865304c238d216dc8532411001e28785f30c9a409c00382db003e3a322c6c6191096194c2c681d90f0917661a485d88fbf11540c487de84c317342aa83b5085a09848b24857864e151a0a4c74d0df60bfa062c07102920312429c4d309ba2682428c49f136121266688d59029e2eea415c3e107ce108c41540e181c22a62422c42f0ca120ee2d8883a9083404c43e8654907f0f5c23b45718a9615c20a4c5f502921e2a41dc88b0ca520e650d84e1142119be337831e906f20dc0af8155169920de5b581571a051e1e12a80ce8cc319843c38b3c90670f3c2a3482f8302116c1fc84ce905b03348bb482b81e61112414c0b90176176a410c4df14f5158e2b18da507262a2240fd05b1595206e3be83e2900b478426542f79aa63aec17b8e54855f0abc5fe458b8b16201240bd12104ca34ca330c66102b2054c63b4815965a098c5974811886619423c3cf5516ad0aa613282a88b17162c13287868ad7395c0ab8d268ad3320c29780d31895159e2b385690ad63b4a2b3ce510ace397212cc2591fb20dc2375c6eb224a2e0c1348e1a8dd739243758e08901702e406481fc9003429c0fe47fd884e150a104c7fd156a2b7427c82088ffb476490382088ff7137426b84e512ad1fde3fb84e509ae24c23fbc92d09b227723f1c4d909ae2522140c7e305011fd65068a288ef31884140c7a30f4a1de414047e98c76114a2f5c5eb08d91f9e26e90348123202c04841418662050417e47e3871e35423efc6190f1b1e342ff47db898e074c7e747d18462461a3d7c2c713d10cee19d837e8c8b13742294177a0fa052c088817689431ebc4a3429b868e1912117c4a1045d0396072829a8b23034c2c8438d885a0e323cbc0e30fa107ae07181ea8f1b17dc3cb447388e61e32013c1d1004d13ce04084f280cf019c81b4553a472154a3ebc0631cbd1ab614f86ac8fa70364880417f8c1205fa006c1b900190e361c68b88809706fc02542a9855223aa3e8c41119c507ae0dc81ea8f9f18ec63e47978bfa1e5c3c543a180ba0e8233cc6790ca91f2e0fb92330f9304240d547c389521f0618385048f7b3bac275417b816e05ea3ddc1811b35090612089b28227044c83e47b78296404c0e4836e8f672a8c2d089ac8f5f134c4a447ad925213944d247a99422139449e47a7946e16844c745978212165a3cfc9bb0937126c4d944a7894e2b523ccc6070c122882365d1750d950cb619688e68f0f1f5c48688011b01181630287988b131e1c26f84e5141d00fe01f89a309be2482210c4210b111e1e49b84dd12751e161da85188d371e1c2718784824f0b7c09383930d351da689f87688f33181c3048a228f2f142c36686548f2b03248e247938fca28cc328465d8cba0bd23c8c7911e1e2a7a3c8c4db15051e3e826854708863faa3c6c10d243d1e1e4cf84e512451e1627089208efb02e40668444894b127c2528a928ed31fa487983ea8ecf006c05046cb8d962b120bdc1ed02f620923b2c0b723bd1d760f981a88eaf11542ff473b9aa6054c5da4735924e11e2399cd9923e51cc628483f709911cbe09480348e1f0a74057419b81d63fea0cbc1970156066a172c13f05ca0cd43878f84842304fc108470f8dfa) (q (ReplayFast.packedGroup 6 0xef432683bf1719009e4588b7f096612e40c680271b1519362e885be8c8f039c0748b8d1b7e056422c9061195518f607b8e5501a210e41ff8c3701d62de4721462181ee395472c841300f230dc07380eb01d2390c2418b8d00c603dc72a841301a21d04280c0bf0c7a1162241c0f716f2395203cc0f71caa396420980d100fe01e4693806503861dcc34a87410ed610e420283ff1c9e394c79784b30a02120c1dd8e5680f303dc72a8e590826034405d80b9016618846df80ef0cbe2e34721806300f2191605f863d9bde362a03cc03901ee395406886730e8201e421c85d1080a0ef47274623971a00e40318e4300fe03dc72a841301a202e41ff8099087231b41458741174a38fc05f80af1d46362c18d8e4c8c4301fc07b8e551cb2104c310800d00c6143c5c6462181ee395406887410872101472783bb1cae0efc0af8b8c8c3f32ac3048e528c370eec7274609831a06446c5810921d5181e14586058b7238fa2f5cfc51a4d03de0798b8d01ee17966df82ef816e0bba2f1c45902b2421465545df841a116226fcd8b1bde349a25ec70319550e066df8b8d05df11640ac820d9f8a32aa036cca7167a0994659404785be18e4795863f0f623e1c03683810df21d6c17784bd041a011c538419d89be047c59a81e5033917761798f9b0dee15843a885ea8baf13a426987130e121d840ee92048ba71e0416f918486c30d84375406180c21ba206fc4af01bd131e26386468b43007482e43b38d8e0eca2cdc4b30a2d16364be89c1045a27ca2c4c13f1f0a152437f84e70e3635c226dc2df04961b4c8dc44a389b604942518f3d062d0d2e1a58a668aaf399c2418d2a843717fc10d81150b0d14ce0d781ab0212203a22fd1ad08be08b44ed4519a346278a289c5130d962af228ac22d1e59035e06b869c87fb103c1fe87b88a271b2c40f450fa0fa052c00d80b71e8910ae75a842b1a9212046a0436186c2143c289826310ba12145a2451396fa12145a1450f9c0609bc1348e44894f072c0e68f6e894b057488d815718c9128664988d3094214540ad8b408943234c44a8b2a883b10746a08d45180a449c69f447b9c763ad41318e74883b055423d438b87161e4a1b0c41d090a34541b08b48892f20dc38640618d2e018223dcdcf184a37248938dca88e314e429984ca88db26cc229c7af14b9108666f84be883b217470b440d85761dc47c1439187be20fa1c6c43521f10d56728841d1cb10d2e4df82c713e10d262618518867f18dc31c8aca833b1acc0ce43318c6e18ec4ec432f898a3e2c43643138466480a176cfc50bc90b6e09586e708f50a4e56d84dd151505ee3fd817a850323dc71b419b8c6e08cc140417b833605ec41042818daa210c3bd4235843a2112115c1d903a21cca114c8850ece0d520f3c23b000d07562e685550b19028e3909096802b07542d089a703aa028c0f381d509ca005411487a7092e18dc6b941e7918a075600a82290e7d05fe17381d4802b00540f38a3702fe2aea0f3c01512c106261c9846c82eb11540c4878c802b2bac00a411d8de21f4200ac9a7002a1664253892b131e047430140158e7e00542729130802b05d439f822b046a2c4c16d8281071e0e4c1c8811b05da079c149860908a6188431c863b0f421bec3cd801512e2354421d89b485272c4c4b441e79246247c6a884530c7224920bac007162625b208ec5e3092646d43b48292802b182431087ab0e3e1e8c37886b1023a079c6248f89002a198c198832f0dda3f540ba86690bad0b6e3bc85df0bba3fd2093c4e5024d0a9e31b86d4852708cc577417f893e05fa140cb730bba17a4759422f824a0a9a0eac55708e1066e3fd84a082f7134c3f140ed8bf20e32060c4350d7502d61558420814b139c362403f8e0e35a2003c0c1014600fc003861d0ba617342ea80a506520d1c14d80b5060e03b205ac6e305c2188475987a302361c143ae897b02d610341898994814b18742ea889305ae07cc8324007814a0304051803f0c3a001c1a48347016a0c1c3c2861d0b5a03b458582db0dc640d2076c2bb0b5a08bc7d48874816b0d1c3f0834b0c4602d48a9850f060e066c44340b581da0ea4442801b2461001e44986530cae42a486285192392001c31140a58182028c01f817b0c3a212c0528349068e1f841839013016a1934289833f03e60dd460a80eb03560a4c0f081d50b5a37820eac83b03a908be2d6889a816b029406090130c3a0c1c051806f0ca216b415d85f51cb63b9c6ac8ee50992201c768861b09162afa052c61d0182028c01f884b1126194c32b86190b5a4524183887d161638ac59489ed0faa26144418efa814718742cf859b0c321734413865310d22bda01fc0a3014a2bac01f8b1312ea25a44b78609179608bc31084a502360a044b840a58146030405a80a50b12181c3ef8b130fee1812303c69b162618164b587e912d1029605a80a30b122c4c4b5897912de247431d84e50149162657580a285c30b7c1708980816b028c06083470016191430280b516261fdc252cb13206a18e44b940b58c3a030405a83470c8a45242d690c52152473c31e82b3182a21ca051c0a30f3226fc2c489f0816b0c1c59340a3816a028c4ca87ad0c7640d430389b08147030405a84a500ee028c2ec838700de1914288856d10ad028e30e85ad13e22a1c51b8961045a) (ReplayFast.packedGroup 6 0x393432d8d26804b0124012408f80e6017e02480090bf617dc05b8c8708b1012600485fb0bee02ec05b80ef171a01247278c871a4e15ac0a791170a7232ac23a84b107a6352a024c0491b1602dc05c80bb06fe30dc07b8e55080a01fc0778b8d00c602cc1d78e43001217ec2fb85fd190e349c2b5814f037614e465586ad1eb2042c72e83091c9a0a7402f828f0516380471f82190b4a0b2c417827e80bf03dc72a840500fe018c3568e5d001217dc05b85fb190e349c01c840b0fa619dc3418e511ca6404440385770c99012605b80b901760dfc61b80f71caa101405983af1c8603bc5c68027081619fc02f87210a723d640f084b30091017e6f7856a804f00242fd85f70bfa02e41458026809322c47294027844a38fa012cdbf016e05540a58d26801300245c680251cae02dc2b5815d041900260128e57004e03dc72a80d1016e039c0778c371b7e14b40048e4f080a01240c68195032232ac6c58609030a394c259840f014622c2024c0e7186e03dc72a80091c9e10140128e5701de36fc29680d116fe1a243a5843e801300241df8e508013039c61b80ef1b7e009472b802701ee39540248e4f00120ffc72983851152131c2598d8b032206cc02f817101fa040c8418d2680bf1abc3a58658801303dc72a841101de36fc0738c37004a395c01380b70f2e1d143a18ff70e6e1a043818cab00be00241d584850bd5017e0738c3701de36fc3818cab01a202dc04b8099031a06442598059830a362a024c0ef1b7e039c61b80f71caa034420280450f2e1d143a18ff70e4e1a0424483950092025c6938461195606347a14025804e03dc72a80d100b239440348411011e30dc01280ef1b7e017c7278405008a02fc72683df1cb610643a287431fee1cdc340833d0132159c25981da817f03bc6df80f11c8601fc07b8e5501a20a740db868a80bf0f54012c08f186e03dc72a80591ca2009c05d80b901662e3402f8dbf075e009405f8dbf01ee395420880d10fba02cc05d80b9075e390c29c803901a2102c04b828b031a38fc0ff8ea3164e445a05fce431c02181482f8e0e804b02cc05d80270172023c02f8dbf075e390c5c68c3701ee39542028e4f004a40441e9864c804b009c0478c3701ee39542028e4f080e02cc05d80b900be36fc1d78e4309ce1d1405f911707a613546a589b3004a272205fc0f71caa0164728841116f1017e0ee805e8133034405b8703012e105c30f408f804e039c074805f9b7e178c5c640598926009c27380f71caa0eec72783c71cb6016461b80e701d603a45c684d51c8636fc36c867b02de1bb43ba8e530f6a201c2b285a90f7e163c4e540598176009c1dd8e4f01ee3954068840500b2390c07a80f1171a017c8018e5d011e47dc3248f32811f393c07b8e55080a009c0688585096a394c20784390a4617343b2405f9b7e1d0c34084b90979016601383bb1c9e03dc72a8405011e02ec1e382c107922e3407d84d5013214e47a5816f082a394c72e880709861612013c0f71caa02ec05b80b91cb2104c013852b0a4e36fc72b80ef06fe03d45c68c371c860164728805f078e026607b8e5501a239ec326405f804e016472880b7017202ec07b8e551cb214ac6df837f186e149c72b84050c35016605b80b9017603dc72a8e590a5636fc1bf8c3701de2e3401c80f51c86149c72b80591ca6026420280d71c9e397414f805f0dbe0f4c2e8405f9caa10147278e43051e0a2c7008e3f00be41b204cc0591ca602dc05c80bb01ee39542958dbf06fe30dc03f80ef171a018c07a8e43082602641458e3f0b72397414f86ad1c2613d46f88748813302dc05c80bb01ee39542958dbf06fe30dc0778b8d082603443ee840a80b303dc72a852b1b7e02dc05c80bb06fe30dc209837d01ee39541ff80d107e21c847cb402781ee395472c8413004e394402c8c37031636fc07780f5171a390c01c80bf1ca60ffc3118099058631b205fc0ef171a03d472180bf01ee395420980d101ae10e43a186810c0e102a06bc0f51c8603bc5c6807f00d203dc72a841301a202ec05b84050b72393c71f8c090532035c7fe908720d623cc0df8d271bd6362a06bc28b05320e14034827d1c66081c0098e010b0e11740b980d7037e070c6c5810f1a4d05ce7fb901107561934245817320fe349a0c5c07f00d203dc72a82bd017e03dc72a841305de2e340788e43053a0a647268e3f09061d143a18ff70e6e16e4729837d07fe114415c83ef0916362c2598d270636062a177c07303ba0bba05fce5d017e039672180f1171a03d42f240bf80fe01a407b8e550826034414f80e50e821dcc05f83fd8386137a02cc0271ca239642808e5301ce2e3407b8e551cb20ff402c8e4e87fb0ff43a187370b9d0166729808501d236fc0758e4300d203dc72a80591c7e0a6415e405980b203ac07380f71caa177c8368605971a2e945e48e008bbf03dc72a841301a22e1a280c0eb1c8603dc72a841316f203a4073806901ee395420980d10e82140407585de804f396431080271ca618145c680f10bbf177c7214605804e394c2ef8e4301ea36fc25c81591955177e14f82990c0a397225cc073016e12e2013c0f71caa104c05b863d0e8a1d0c80887370d02009c72180eb01ea03c461b8dbf07fe1c0c2ef44b99f8a1162013c0f71caa0a7414c8e4d1c7e191c61b80271c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x16425f404b9ca21214010800d00ca036403f81c10096396425d8e5d0ace2e7c7fb83b08097394406c807f0a4e012c2438e5307fe2cfa025ce5d0ace02d2001c0131c9e00e40248d2700ca30dc06c80091b7e00041ea8b8d029e32ac7548e4d000607ec25f806b031a14e46c58e590206012a001c0091b7e004c72780390092349c1ea8b8d029e32ac754847500ba000c67c8134800700e40048dbf0092349c00080131c9e0f545c6814f19563aa472681c100ca30dc06c81fd031a067c6c5810300063964025c4130096381472985b51c7d000e06c807f00020eec72884111c0a38fc1568003043a397472982ab0d863a1a02cc56b05422e3401083d71cb501260048eeb1b7d00e60098e4f001236fc000827b171a00940048dbf007201067758d26807301040c68c370002004c727827b171a00e4721814f195601741e984d5171e19d434091030b2238048368e3e808300040098e4f04f62e340208e5b07a6395c2b5815d1956041c44640418002004c727827b1c86004c7278c3700fe10dc0048dbf00022e343f58039171e010433e86a707761d2c1aa8b790a4607f40d881cb0ad20a747264041971a00246df80259cae15ac0ae907f1955006678c8635041d004e61b8405001236fc009801900823aa40124041801236fc7548e4d001a2e3403180d900fe0004020818d16fe19fc16b82970ee60704021c1bd09bd01060048dbf1d5239340068b8d00c6101406c807f000201043a187410e6e0b5c14b8773015e07040de8e590b9e349c6c582f91ca501063dc85231001009672680890116473c6c58e3f061e218200cc013171a30dc72180250e4e004c5c68e43186e0064012c4050d061ce43a2840b1c260a2c72e8e3f0b72168c72940199c862e340318405008a01fc0048dbf1fee40442df864d0db22e9413780191956016c01280411ca241fc1e3856a808332ac0048dbf06f210441d683950b960e5c30784610a9604bc83f84c1033e349c3c18d8b03761ab42b840259956018c07e81070212349c2b58d8b03761ab41e38e5106f210441d685cb072e183c2a7857109821e0a00cc0091b7e053c6938bb320f5004e61b8405008a009400c801b00a2013c7008cab0082396c2ac80431c8621d470782370d06004c1884043880a01140048dbf001a010c0248e510e4e0f241cd84651cad012620280d9001236fc341874516fe10e40c681930a4608046c54043880a01140048dbf07460de427b83970ace1c8c25d87291cb2172c245907b1a4d01061ef83cb1cae449c72840278d3e05a2006c4150826397425d8e58801300040048b8d001a349c0a68feb195500960008f44801b37bc0048b8d00020034655815b1cae3ca41ea8e4f1b1632ac0c790831cb20f6c1e48e5506aa038c295806921e630da006c009171a00043c4400980e607740ac8cab205e1162000c0b70012000461b80e7070100060128e59001236fc07b8e550a56104c068807f009210e43a187410e8e1a0435e802703d6025c0008043007200347008b8d21f6390c162809a804f010465580091b7e009c05b818d03220162024c0f71caa10140248e4e808303dc72a80251cb200246df852b08260344020819500d2393c024920d012d012601380f71caa02ec1ff8c091ca500260248cab01de2e34004814f011e349a024c027004a396400482791b1606fc024805f043208fa02fc0b7017202ec1bf8c3700fe03bc5c6803901ea390c07b8e55004a39642098ba51c0216fc2b4828f0cea0a7c14c86811cba38fc2e485b91ca5012607a8e43016e02e405d837f186e03bc5c680f71caa016c02e8ba51c02393c2df828f20be0412013c025001217f425984cb016e009c61b80e701d20e02013c0e50012009c0c68115016e02c418e8e3f01061b3472682a3004a39640e282c1051601245c680ef1b7e065404c8caa809303dc72a80251cb2104c00485fb0bee17f4068807300c600e464186771e362e9472984050436393a013c0f71caa009472c8413001203440248c3700fe017c6df80ef01ea2e347218063007201e40478d27017e22dc6c5802701460254726870f0cfd02fe01c806300fe1aa47ea90110d0a1a442df82c30129028e0778b8d00121b340cf814f1955023e088907a80f3009472c81bf07f9017e0248c3701ee39540128e590826002406881dd0a56017c726865b1a4e01a4727845902aa028a034c405241a2dfa02fc0251cb203dc72a81dd009230dc00480b700be07ac1ae8e4301e21164088814680bf009472c81b901ee3954295807f0826034435c86bf0ec61d2c28184390c860ffc72e8e530b720a8c03c877300d23942024c0f71caa009472c84130012034407380eb01d22e347218dbf00c6012432d8e4d06ba0a740f586450d71012607480e708b1009602f808f009236fc00480b701ce30dc0128191032a362c65583fb0133013c0634025804a393c07b8e5501ce30dc20280f11c86023c00480491b7e02645bf867f0d121a943a58e131cba02fc32d86cd03b6349c1058d8a817f03c4721808f001201246df85fb0bee02dc726837306ba25146438d27027e24d2047c049011e017c07381aa811f017c0c680251c9e01246df80f71caa034407880e71c8630dc2028b7f004e1a1c34486ed0e96384c72e83b31c9a0d741674025811e2e3401280a387aa395a04cc1b7036a) (ReplayFast.packedGroup 6 0x3dfc43e850503ee189c1ee84a1025204ac00a85fd08aa00b40ef8049035500b65aa8f7f084e07dc4eb852124761d6485c401583ee20cc23b400b925601044db84d9002a00b44c7811b00163c2a020c015005a046c098898f109e1bbc37d82df13663e1419484ab047a00e46c680411396017419a85b7132d033e4d384e1131e0b7c8c589b2801718dc31c89cb001626da05bc01512560d6c06380b7135a17c44e5866b131d02de49589b309c602da063c9bb1256263c062c257136500564e48015137d00b64c7892b13660b7c59a811f0dde1bdc37d86b50ea23e1425b8329135a12ac28d8d8908fa17f44db84d9032e05ac0b68321132d000e4d98003135a031436e87c50dfe04fc68340039366000c22484990f8d000e06284e7005a078c49581dd06660d6c32089b3027e13e44db80031b320c046a6910506a50316273802d03c624ac4d984f9136e45441728996805b26cc199802d1376127427880c3842217bc3e3402d866600b44db82df0e5900b6199835b0c8226cc09f802d018a265c06184e70a1a152416e87ba818b48a438b8580818700b41ad864119de06048a885fd1b360c840f7822a805b26cc199835b12561fe401687190e36139c3a787a50dfe12dc78e851d135a27244cb84ab1f5e060c33340bf828a06042da8322817b107c4e540b7a31617a48c9407b953e1e44117407183ae1f42024c3a91efd01066c484ab0b2d00e601c850b00dd00e601c8049095e01c201cc00b060a01242a2803900e20f6c0018f048073012403880390082185405e404180921514634804100f60954193407b8a161954005807b03a20604169407b8a16195400581332122010402485450a1613342ca845504561952024cc690a1601ec05b81f5033e1e2c26685f5008208d402440b78a1601ec48c800b016e19e406285f508e102de2858c69069e02dc2fa84c90f1602fc29f87f30a6a0d3442d8656817f00e403d40b780f605d4098407b98d2142c05b86550cae17d43c581c710b602dc28586550bea1e2c6f78f6f001603bc182807a816f142c05b87f3095e02f6005804a816f072c0058c690a1602dc05682bf085e0d4447881fa816f142c005917f009501a60d0833a801731a4285800b00d207c42b681f9019e175432b407b8b5a167c42440698016142c2a2807b00d2195a03dc5450886142c005829b1ede112c2a282b30eb101a6221829a8017142c00580cd0176032c05b85450846218c214806900f502de065850b001607dc1fb807a816b10c440840b19dd6404c1b840af84ce2c5a052cc331876099459240a39cfa38a204dc34506e102662b386c0812f1f544b48233131502568cd89c3045a27d2047c343063d022e2c68e2a811307e40f885d9070e033a043d02f23de05da03cc6b7229901a61ac82290bea15fa032d0f30a65018e125800080bf32946588265167500ee862803a801f003c5b34059827e136a001cdef10fa000a025c23b009627c418580588097017c025831300c62e6c4e9406380962c4c02fc04b0476180c18187a700b2464424f824080b30b541a58891137d012e16a843d047616341858e14809301041bb40438bd247e2020c50b01860afc32a403b85ae15e490e402585c20bc2011cd1716f6054c6d940218fca0bac8fb4013993632ec1378b32801b0b241ba4009814a13ec6fd4003a3de132a000c0091b7e004c5c68025001a30dc0098b8d01a6018c03f80031caa00246df80010a7a00840fe86a70362072c0e48e591c9a349c1e083cd1ca20d54727848b06f20eac7fb868f053a0a8c75c8e428043000c72a83cd1c9e0f04728837907b2396c01080091b7e14f40068c3700262e34069807f000200ec3268e4308423aa40118eb903da39346c582a30022067c72e8cab04a6053c021403b8006395400086730e5238bc72e84290889008e0108e51001a30dc0098b8d01a601fc0018e55001236fc2108ea903da393400881bd1cba159c15582d08027000c72a83db000639540048dbf002614ec72c8e5707a2393c1ee83c51cb63944246872b0e4a41348788cab07323802009c0091b7e004c8268caa803304c4096810d08ed004e08d80091b7e395c0a88d271e9200346f781ac801b00246df8013034a32ac00c8b8d029e349c0ae8e57000639542e2887d1cb20f040e4808707b2396c006801106d2432c72e86570ace3dec7268593138d00360018e55001236fc00981a5195600645c6815d1cae0f0472883cd1c9e0de41ec8e5b029e349c43e83550342362c00681c90076020408080871c86135406e87d70a5e2d8414b855b0acd006601180091b7e004c0d280031caa0f441ed83dd08fa006472b4023801236fc00981a51956000c72a853d1cae05740204013800639540048dbf000243cc5c6801303fa14f472b856b02ba008c6554013a1e62e340048dbf0392004c6934041a1e62e3201cc4a90261004e0a78012801b06fc43e8e588007000c879800c8047015483a400d800600246df800d00273f6c655400d801236fc5c6814f0081000e61b80091b7e000c0e38d8b0096012469380131c9e2e342b5814f195611d408181cb1c9a00e405e800d00ca0364098818d03da38140118e3e8097004c727800104f5000e0248d270072004c7278c37086e00246df80010006395c2b58b8d07ae396c1df804b1c9a0ac41b4835703f6)) (q (ReplayFast.packedGroup 6 0x61c39a917308f101660838337049604fc6988d2b1a5230048938d2e80ab04c40b64049843e00561468267195e12042ab400f8476059c0a780590a86151c038801302c23e8400180150c4e20cc02480f706c20d9406e81770306004c1b290a92182363409881ab0302003c355800300e2004c3ea8095022a125c020824b066a1264522400f800601c435587d5001e04fc1328b408093059c02c854702c20ea402a84a0802b059c00a80590a8e110c7d080030c5a211c2fa818908f20e7c07b80a500924452052c2cd015602940578b1504da30a2057c273015d06260b083a10941059e0a780590a86139c2a3844300e205847d0800300e643cc3c790f707ba0d04919810f82ce043a00ac0590a8e110c00f8f4502c200541ce916d0941061613387d8802b007c02c854708863d140a783e7030608f400a916c83070584250417780b2151c221803a829f01642a3816102ee0f141dc8031003e0e2464484a080b3053c02c41779f4205da0a7c1f700260dac03881611f42000c3c7823d0b421e7412e8361047205141e1853e80b305847d080590252053c0bbc1450d26110429f414f8006004c00f8fab1e8e031a094c25f019a1242087c879020e0cdc450824b021d01660f881f700e205847d08003047605dc09488791192041c19b861300b104a63ea814f02ce04fc094848118dd05de00981611f42000c23e817710ce10340634177802605847d0800308fa0d046b48867079e148406380cd04bd05d60e68a4282e74474206417199e635ec0a68df882db087c43c4167846244c43ea8af50a310586775887d0a85054e24c849d153d053e116823107e905162188a330b563d320a0c13121e64134299413b845a08c44f84135a1e64134818922f0355010609f804116a504be3c8825704062a7a094c23b18e6328c09f809680e301c4001411f84621674233411582ce04545cb815516890456039826f022a1bac1b58040822b055c0af8cff06d63492087c59d0d9d031e250836b018d043604e88b905760c7a083c11f024a24e2082c0bf04c63214651815518c5040e5cb815b02a22d9c7758b448203138411883930bb9031e06386ea81f728ec56f8aa5046204942e9856280e301c407d85ab157d03ee038862d0c2e2afa069c23101a503de15d885280e327a45128071157503d67b2857281cb08e415d837080bb08c450e861105be092c02e40dda39e058202ecda50eee1e0437d86d10df20bfc13b814f22d1016e7d5886b108d004e02e805b01ba18c42fb85f51e7e000c00980e5049629045128ccd08ee2874098850501f628c482084f114063b7c08b8f4e81cb1c4407240138006017402d80dd0c6217d438880f50a0a11dc098801300c6289424c8a1c802709748a3825f2292007405c8f45002503d600180e7144a1274518405d80ba03d402d405d946e0e3c02d80dd0006157c118919680b718c42fa805d01ee03ec06e87110c6a3cfc02d823b020228f404a82df160a3e1a080c6370b32066c51a8143137903ee23b879080b7000c02e871113de03ec118805b093a1c444f3405b9c4e2ecc06e8ccd00b603dc31880fd8bea322207dc71115bd03de1c780dd0c6a166438889f71c0e2b7a02ec6310bea03dc23b86350a36141402e812d005e391c08987110f1e09740018ba510663aa451d89f7045a0fca07bc711154a14143888abf1476258c271820281c70e4c8fa80c081bb03740718711024a2a92071c0e301eb1c4400180e78496039600082bb22920db2071c0dd024a287206ec6310bea192a06bcf03146d034e11689e481a33d6c52740cf89d22562063c0cf094a031c0a883ec819f04ec40a826f04d2325a00bc2a502ae005a063c4a52225031611c8002817f10746e88d47029a32fa007c00f19fd02de05b80bf1b7a09c46e240bf84ce098c6e940b79b6236bc1358dba80d301a40d086e4813f3d147da8c8f060d011e2a587d1046216746334019803211f2016c4dd0801002e5d28003931e000c062892a800f02dc001c98f000e046c42786ef0eaa3de400189bb0016265c43f89a71e16048c2f389b7026626cc2738f76804b000c003811b1376126c5ad400b931e000c003811b0c7621fc7854007801603440638003000e27240168615068e470c32980bf004a027c0bc81a8805b26cc4c780c7000626ec24e80d105be272c31b8211065202fc2eb89b6800f002c4c780cf09a2001a005c9b3000626ec06880c7133a00b406989b709a618e44c782df031a0c3440e88190c26113c27480470e161bf400540d383024792016c0031376031c016847d1aa2124c4db86390bae26ca062c003018a26ea063c003018d02de05b899c81a326fc001887f132e0c4c3e740cf80061e7a034c1c700d1023e708808e818313840c4409181221e42020c073102d00960fb80c08017184c0a04003804a272c00580031339009601280cf008226cc4e480d1135a491c2548511131e141c27540d1804a01044e488a7007219b44db40cf807226dc01289b300822724453866d135a12a43de898e808312bc79f402580160c02001c003131d002e00580cf095226b2005c0250f82002a012c025095600b606789ac804b26cc0058b551efe109c06789ad002a1fb41a08c8f0bea17dc08d812b139611dc01289d70a42110c0c08552804b263c16f8997004a0cd4418401596aa) (ReplayFast.packedGroup 6 0xf741e880fd0c5900a601484c700662374053807f010616d42d78f81163230ac34c8c4304ba0aa461a4029810a01fc62c8c2702be2c7a00dc4af088620940d790f30752006c2a181d3028e1282010c199111e135c09988aa802f005c4888019895e002200bc8f90332137444f401588aa20bc0c0811700270b6c226400f83ce18740254009a23a002400b814100e2005c00a8c8f07960f741eb840d001e00240a9850f21e6000c0098059000a31cc6788caf19ba338410a807f027a04fc09c80d9080a011420883791426091c1248fc88027004c00b801500320d9c07781ed1f06037442d4019a1e606ba00ac013002e43cc00a836b1ed206bc00b8013002a03c47a2801f00e2000c007800902a63da46c390fb06d6143c039801902e200841e283dd00920152010c017002a03c47a2801f004243143494021802601c4001800f0012005c03990f30a1e054c00a90fb1b0e3da4078827b1e8a007c00c836b007e45ea00cc4e7028a043a00ac071001e00240a980170a1e43cc00180151fd63d1413d90f7003a007c12e8019028a3a0c010817500b20414657402180e2000c0078009002e054c00a8f4500323a0c00f814522f61664010851709ce007487b8feb21e61e440d78d2d03ba4444066827f18620cc43844019802e00547a2801d04ba01c4001800f0012054c87b847b005201c4001800f002e143c0048153002a09ec7a2801d04ba43dc23d801922f600ec2cc802109e2025200cc3c507ba18b4415801880530f2c403862d003317d40144015801e005c00490f3017202ec07980ef0eca097c00a8019035e01c4007800902a6005c28790f300063eac435869307c200fe02c85991ec2008200ccbb3101d005600b8009028202e412f8071001e00240a98765000611ec00b80ef0a1e43cc00c83bf07ae00ec00a81af043d006605c825f00e2003c00481530eca000c23d801701de03cc05d8019100e1a4c1c48028803301c4007800902a6000c23d80170a1e43cc1f0803b017e166413180211b8614ac738401780e2000c0078009002e166401f80410032002400180170b3200fc02e804180122a8c00980710006003c00480170b320084313879101ae410427384f114a2470c571403f8006002400b859901f5008654f844900422b4c5408231024a038a010c7910c1e0064517914d05be04fc125814880331e448c0918d0efd005e004800f0006004c00c805b0472005c0108f65084a0f9c409921f018d00a626482088043004c00780090032000c02d801707d20fac1c183a1018d0066055825f0efa0fa200bc00f029602c406580f48013002400c84770bea18b4038845708fa04ac00980211e8e0dac11d8003010e003c88e802906c20f0c3758d8d050e0d9c0f691fd033e16dc5268fdb088e127400b8a311502084c53f40298156206c12f4021a23a002400c847d025640ec2c18477047601c4043800f000603dc0bf81350041006600c801300520e944138627223a0e7445c825d04be088406687571d1900a6009801907ae08ec0048071010e003c00183bd06c20dac010c6ab0faa27b424e8040803308ec00480130c5a46fc2fb85f30c2e11e439a801921e609ec7b4904d073a02cc8e081ab01ee11ac04f831b044d00660388003001e002411d862d0c2e46fc23c811b0c02323c04380190772008411c80e5048a043415d819f03da201457f8a4d00c200a401f87f51e5900fe16f91690dde1bec24a4029845a1f5404a833512b5008600780f9218a111200cc62d0c2e08ec001857307d2033405d80ab05ae08e2004c23b001211f4004801900a601c48178003005200fc01086ab00be08c408d800f02f60cfc289846f093a3c2c518405f8b420962029c0130b4208f4038902f001e000c1b5880b1eae3f5c88e869306c10026010800f002600a401f817b000601c4004805306d60d94057911d073e0b8c02f80b5023604b408581090642293435582311ea227fa05ac0090026014c057836b00060e7c1718071005200fc010911d001e031c02fcdef205e162c02f85c109e2033a02fc46f00be12740ae883d020502be88e914880a70024009811300a602bc313911d001e13bc12f847310161282057c62d237e185c12e85a108f102ae09486170afa18b2029c1130012000c0388239077a0d82004c021005200fc007800300e2143c1df83d107ae014c13d911d237e3d1c05c80f104be0dc41948479023602ac0578009041209c421540af801e27b2055c003016e00a40078071007602ac518916905be20c2055c529050102964f681e522610086014800300e2004c64786151ede45fc8e1884106ca0e94010836107ae004c0148f6f06ca01c430a88410006323c8bf83a5238600841b0847d0033013c00c403b88f634842458e30804302d42bb80208053004c007802908aa145c7ac803b06ca3b247c1403b801e00a422a87950a2e17d431680a5229e3f5c01d85a108f90296007802908aa145c2fa862d1eb2115c11d8071028a21f4001803b06c23fac23e403b80e221f400183d7077a05cc1b0402980260294038887d001e000c39a8479047a04b42d08029176600ec23c911d028a09741b08feb0722323c3b2403b899e0d942d790a91f062012014c73508f204b401485a108ee01c443e800f00063d3c28b8f590c5a09ec7c0911d077a097401d8360814b))) (q (q (ReplayFast.packedGroup 6 0x26c8bc80a0800f031401a8e1106420c9403482b70b6a001c06780c7017e0ddc8f94035818a00e404f85fd05d2033c0468035051207dc02540c18ffa035a034c0c500d20b6c062809f00721cbc539409f818203340674007818a001a044c7cf00f901e60078003015a008408f405b80b6022c0fb80c501ba06aa02dc01b0042063405983070476016c64d908b185a01e44278f790102024c7858637011101e603c8093013d020615380808043036c010821e81bb07dc18380a681b7046c0fb81a9246600646f790f310f5029e1ba80eb00190086010811b014e48cc7fd8fbd19f100860108306814f008405340d99aa605346ed40c3893a13c419980c2811f134c26b808e81af12cc2904007899a001a067c4cf000d03361fc8006818f142400340c58302001a060c45b000d02fe22e8006816f00843e1401383da004a00fc0b9003d02d62e68619229502ce04d84e5011502c6596826d192d003e0078ae0815f003c14940ad801e2b9201ec00f007902ae007843c814f003c10b40a3801e246a050c00f1581027e0078a168137003c545408f801e2a12045c00f12c9022600789fc810b003c56d4083801e2ba2040c00f151901fe0078aac80fb003c52a4079801e275203bc00f132101d60078aa880e30c1c022406f801e28fa035c00f13f101a622a8006803f033400f406793ee0b1c53440618aea15ec2ff405581aa09d41388fb3165900a63098494803f0a0c0474007803e001c257800900a9007e516800700aa00242568061003e2ac430682df0f22001c00484930c6e019c27884ff09fa2a3c09f914d024a11243af874d0d3e1bf4332816302ca3e1417f8a7b0a9a152c06d8339020200a2033c60d0f22001c004849300ce2a7c09f807880cf477454e405580aa2982030c01f00aa001c52f8aaf001212bc2568ac515364774515405580aa007c51682df066608445584055945a015400f800705be0ccc56384ab0b122ac202aca9d13d601841168987024a007c02a8ab080c3049400f82f50dde1bec51682df06663e14558400780c2001c567406183ce2b3a02fc0170ed901760928a9e80b704ec001405982420cba02ac2df05e21bc419986fd1f09014e2b280e6809f028c716404d85aa385201cc2e70509006e01c801a8087003c0214049808242e2022c0412395010e021861515c1010e02186151392185430c804715c9010e30a8a3e8083010430c85cd0ca60d9c2ae80410c321734329836710aa02240f3804503e601240218a78809328fc56d896510be0672022c6190b9a194c1a3885500de09841bd4043942e2a1412b894a8083010402180450b3e079c11d808a808b01042d64043860e01060048615094e01041a391cf0836103432985e110b618ac07780448083010c2538615001201dc3b885e110b603bc020862b008b08ec0624041894e010c03b885b01de18542f087710081010e0048f831d2e0d9c6a583df081a010611d800a807f0c1c1ba403b8c2604fc37d87551f0a47a42474033a04a1972002c00500cd00a60028ea0804b0e4c11881010bda17bc2b09167018100862558008803f2b4400dc01b159e007c25780092425007e5648ac700422b342a5801f095a323c2cc89b70462010c0168a7c804316ac0ea401f956228b454e87910405006e0f3800795922bac0034017824a3cf200ac36305e9004e0bc809b03523be40d5400580261ffc00280250027005441a801310b1005600281e71111001600b8889106a001400b8006800b08b4163800500fe020c14881e30dc21c7482b401385be01fc04182c7045a05f2002c7f11222005c002801311ca00542698198802b226426b81988027006c0c0882f00fa005430a85b303321e4422a80130ead005600d888900fa00543c888f9003e245c31b86da803f021403f873d122e216444f83330c1a19c420485a68037006c0408083003e245c4448877062a182c46b401f803623e448b84f111ad006e03e80810106006c8eb801f00423dbc8bf85b91b2e42440568d83039e020404185bb1b2a14ac47c4021803e006c04080830042073c01480331b0603a48ac821c8067020c0408d910102020c16a8d8f06ba2222014c01b003e008432780ed039e06643c882db21220282010d1d70c2a16e47c181d90692222a00fc01b03c23dbc92481d106a1006e30a80850106006c00f8021034606840e881990f2248bc176888b1a7632dc0a68dc68043007c00d8615010202140418d93076e222c00e802122fe06643c880a108aa3d62010c0850102020c010401f810202140418f83003e00862d88d92803f3e0c7b7801b010a020c0d181a103a616c465b8dc705da053469d401b810a01fc0418c3f003616c47c1401b8c2a01fc0428083187e13cc1db888b0446093c62d89e1071644cc62a82d5181a122c62284531011001600b808100fe020c25781990036151c0fa8029095e151c0fa824d0a7e3e84010847d000a29cc0d6801f009a01d2002c07f00d2001401988dd098e469c1f14033810a01fc62c8c5718a6118c201888e804312bc042807f23ca3eec45a800518b205446f58c0c8037110c00d853b0066008421d83cf068100860cc801b03ba227c270807d0a76037c04080211102230410288648067020403f8083005301ac7ed8c170b6a13ca00dc443095e3e842a18825003604240d18029009e) (ReplayFast.packedGroup 6 0x16002801b176900160028ddb00323b640aa815b1aa63f7c6654019800e43cc00284ad00320364665880f0f9204c200cc007001212b400c90f3000a376c7ef8def1996069c02e81e9074d0016003800901de43cc826870121e23d1413d8ccb1aa6389400e80371d8a054407f8ed9095e0f7c1e481ff22b2203476e8ecb1fae00ac1bc80011d760bdc1338004803700240128ddb003245642108e990036000a012c07302b21cec8178cca803701cc81c826f229e389200cc007095e3b6400c8ccb205e354c0aa8157176a41346ed401982b605740a88ddb176a1c046a9401580120c02008c009017a0132006c0090476025405e82d51c3500260038009001a01cc008849300ae014c01c80150052087c00c8449098a1d343a986a300e20044022893e8033001c02b80190f22004400484930082255200ac053002a0044013401580a600448ee8024801b012400a8053000e00cc00c803d088e015c3c880090926003402e801a8067004401e85fd104e0c7c02d8054801b015c008821f000e016400680110032015c0988003001218ac24984c500aa1d4c1b886a30df2077403481690f9609cc0194059800e006401e85fd088e209c02b87910012124c09284690ea61be402a8f5b063e292202ac007001a015c0088131000600243158fb300de1f2c02a8b30807b001c00c801100120034314803d10162ff200ac00d0022015c001836b1f62014c10f803900da00544aa4053800e006402b8a9f0022254450e825715290126003800d0022015c0988003001218ac10f823b00d500e600380190022015c4ae8ab5025e28c2014c0070032004402b8967148204bc5614027804e24fa012c9551576049c53b4011800e006402980570006004450e812500490046001801105be014c01c8125020200a455d4039800600443a986f900ae1f445514011800e014c02b879100060034004862b00b201945518231152a04fc0088075009208ec0438d191a460f544098b430e2a09d401c8d148093015c54a813f15460e3c20280870476001c0018231001a002431580571a462ffc2ce90f3154a0f945a183b504da09d46888d152152170a008c00700ae1e44029805900ca2a8c54a813f000608c445d8009001a18ac31483db0efa0ad41e0814b0476348c5a1826d04ea344468a8011009101d602b879100a601640328aa3153e2a5409f8003046208ec00380030012003431586291a3e143c775887d23de00f4121406580b20b7c00181252112040455d405980ae287409290891449014e02b879114ea0494029908914ed014e50a805714ea04948aa4029800e1d4c37c82f30d461d3437d8009092604fc9058028808b001c004849305be00ea013c059144900360068057043e000c0328007001a015c0988053198e00640228027026e122c66787650a82323405490f7014a326a032c00d00ae04c43db8c6a80a7001c004804b001a015c09883c9078e2ccc668827504da32ec8a4800080971574003404183ca005a00ac003232a1f5400a4027800e015c6a5800d001215741ef8131043e1034001823b166600041328c9a801b0034020800700ae00340fb879103ba00242498027153e2aac50e82df0aba3bac54a8aa509e204fc2988d570ede171c00f8d850dfe353c6ad856f0051009e0018045024a009c50a8025804a28da022c007000615745128053157d008e5258a04801f13c456c400d801a029c0d5400d800e015c032800d008a0064062859b1bde08ec011804b152100360038def02d60dbc1ba8329001201d46a583df001e003203ac36f20420dd2007c0eb047606bc08d8525001e008a038c1e502d101be03987cb00aa09cc64c406d800e0024315818d00ae04c40358629055e47bc036806f04e61982037c18d00ae04c40f28c8480db063402b813103ca2caa035c06d030a02c2034c007001218ac1b5880b229e035202dc21f00af001c25680088097025427689ec8093001c12f8bfd0bf2457a01ecfa704b100e61b586c9035d009e0038613027e0b7c0048493024a1d7c34f86fd02c630e417e4017824a005c0134021800e352c5738a69157e030c51d4013975e387c1378e92801f000c1188a50800f012c003800f0072016c01e800f004201ac00980030166145201cc06b002602cc31c800f004200e2009c013016e003a01cc515007100fe10e801f81923e52009c0750136138400380830c6e004c035401b88d240fc0684007800e148c00740078136021400d84d7000e18ec7a8806b000e3c84001400780fa026c0388007007e0b540358003011608b414a801f00ae2c0a01fc2c1009202aa01ccf0b00ed00d638f8c70803f024c16a80ab003d003e007804a803f2bcc14a400f815e01ac001822d001e02240379189008e1be405680b5231e020a009c06f0286000a003c04b00d6003c03780032372011c00f86f70ea23de437c8035000e004c00780a10102048c31f81190c6e028c034807e806b001c042401f816a02b2009c791011e0244034400780960234003864103ee004c03c809f0aaa007c2fb82e704b200d48a9838d01ad00d60fb85370c4a0c641448038803f023403c85550c82001c00981f7006a007c05f91530eb200fa05fc0d70fb610d486285bd0636409a04fc0c10a850236041804b016a01e201ac035000d00e60fb81ab0752454a01ac3210652)) (q (ReplayFast.packedGroup 5 0x1402b8791001d0046006800500ae1e440048011001f2a7c00780130006006c55f8001143d006e3c88a9f0006080c03d822d139d004e00c8055006e00a48208063021a293a007c003001e2ae455f801b143d003e002805700ba2a7c3c8849300f608c40074011801200440018007801a001402b879100260064029803d000a124c003401b80ee018a003c2df0c26112409f914d0ebe1d3437e800705fe092c0124013801a001402b87910026005e0f4800d000a015c3c88493002e010c2518317023a2a8a00bc00d000a015c3c88017157e080c553401785be0024308824b00c60bec8a49147021a0cac01186a08027001402b8a1d0026124c0f48da3045e005c3a9826f0069004e5138a190086128a008c4f100322afc0018a250003092c19980110001002601c800507be002400e825d00a20082004c005001a3d141ef83c9017202ec00d825f0bb602640044011857645248a38012801f28bc8b08ab2801b0194002c05b047600141ee83c30072009c001813b001e007c5d28e21104612143504005804e004401c800500b6166411d8003001a00b41898e15007636943bb8f1f0056011c01e402b858e1b744e9401f847600e4069807d1c290036273853e800b0014006802b000608ec01c801100d600b41898e291c2a007c033803b04be1542016c079146e0d7c024400d807204a400686931f56000c43a83cb17490036219843100d601d400680110476013c04b806f13da0ccc2938ebe805708ec00680390a4e27b4710802b1c290046035823b012a0042015c48100f900360068027808201a2007d22b228e21c2006c06b001a3b7c3b2801f008a019c001800f0056009c04e922b04a21a32015c06b0eca10b401f80e0804f16f42f9802a801f000c584802700fe01340168048801b01ac0068abf001e2b9a006c07f1dc20034001806b074a20a4036922b21ee1a32006c4e7010211fc00682bb20a50036035800c8103139c03f8ee100d604a4040807520a6000c0318a4081030ef476388071dae1a4c1e183cb1f5600145db86f302dd01fe2cc805a8013002456c4067803e3612010c8750005002600480208077002403340078076001a03ec00908d901e6004834a80ef10340034075801220b2039c6d7000d01c6004832c80df002422f406d80121f32035cf3f000d01a6319800680cb12bc003405b8c6a001a02cc617000d015e256800680ab002453140538012296a026c00914b101260048a66808b002416c40418b56001a01ec009141500e600482d4806f00244cc40338c5e001a015c631000d00a60048a06804f00245324025801229aa00dc00923ce001a00cc00914b9) (q (ReplayFast.packedGroup 2 0x40bc0398def000600cc02c825b0bb61a4c190809900e22ebc66181591ba9000e287800180960034002800900ae004400780010032014c781803c8003000c0068009001e001c0098001157e030c00b4013800a015c50e4007801a0024008800f000a015c3c8849300be147a000c00d0012003c0008006801f) (ReplayFast.packedGroup 1 0xa800123de052c83e80c9005e0444002800300c2096a001c001029641f400190a91766002a002c00120fa0444018802f0296032c0648eeb2026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32032 : (runProg 6 (evenMask 217) (s32032,get4 s32032 0) p32032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h84 h90 h91 h100 h107 h110 h117 h118 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4136 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R Z5426 u91 91),Z808,Z808⟩,⟨Z1931,Z6904,Z1931,Z1931⟩,⟨Z3018,(R Z7491 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4431,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5733 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2194,Z7062,Z2194,Z2194⟩,⟨Z3373,(R Z7649 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6219,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2423,(R Z7192 u28 28),Z2423,Z2423⟩,⟨Z3579,Z7827,Z3579,Z3579⟩⟩,⟨⟨Z635,(R (R Z5088 u84 84) u91 91),Z635,Z635⟩,⟨(R u1 Z1678 1),Z6801,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2652,Z7294,Z2652,Z2652⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4182 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z6933,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7524 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4544 u56 56) u102 102) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1141 7),Z5772,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z7090,Z2254,Z2254⟩,⟨Z3437,Z7699,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4910 u84 84) u102 102),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6726,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2453 u107 107),Z7211,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3620⟩,⟨⟨Z680,(R (R Z5140 u84 84) u102 102),Z680,Z680⟩,⟨(R (R Z1763 u102 102) u114 114),Z6823,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2681,Z7364,Z2681,Z2681⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4330 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u100 Z2061 100),Z6978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3211,Z7572,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),Z4587,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨Z2320,Z7126,Z2320,Z2320⟩,⟨Z3491,(R Z7739 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z512,(R (R Z4976 u56 56) u120 120),Z512,Z512⟩,⟨Z1579,Z6749,Z1579,Z1579⟩,⟨(R Z2502 u110 110),Z7241,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3689⟩,⟨⟨(R u7 Z722 7),(R (R Z5181 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1849 100),Z6852,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2842,Z7417,Z2842,Z2842⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4380 u102 102),Z88,Z88⟩,⟨(R Z969 u91 91),(R (R Z5629 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2136,Z7038,Z2136,Z2136⟩,⟨Z3322,Z7601,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 Z2365 62),Z7154,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3531,(R Z7764 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R (R (R Z5044 u56 56) u114 114) u120 120),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6773,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7261,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u12 Z769 12),(R (R (R (R Z5265 u56 56) u86 86) u102 102) u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u100 Z1865 100),Z6887,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2940 57),(R Z7451 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4155 u84 84) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5438 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u54 54),Z6909,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z3022 57),Z7497,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1077,Z1077⟩,⟨Z2204,Z7070,Z2204,Z2204⟩,⟨Z3380,Z7673,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4700 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6555 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2429,Z7198,Z2429,Z2429⟩,⟨Z3596,Z7838,Z3596,Z3596⟩⟩,⟨⟨Z649,(R (R Z5095 u84 84) u91 91),Z649,Z649⟩,⟨(R u65 Z1700 65),Z6806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7314,Z2658,Z2658⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4227 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5481 u91 91),Z864,Z864⟩,⟨(R u71 Z2013 71),Z6946,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3107,(R Z7528 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z304 7),Z4558,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2279 100),Z7096,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3445,Z7718,Z3445,Z3445⟩⟩,⟨⟨Z473,(R (R Z4915 u84 84) u114 114),Z473,Z473⟩,⟨Z1553,Z6732,Z1553,Z1553⟩,⟨Z2461,Z7219,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5147 u84 84) u102 102),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1782,Z6833,Z1782,Z1782⟩,⟨(R (R Z2691 u36 36) u56 56),Z7386,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4338 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R (R (R Z5556 u56 56) u107 107) u120 120),Z924,Z924⟩,⟨(R u57 Z2086 57),(R Z6995 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3254,Z7584,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z330 71),(R Z4594 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1199,Z1199⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7131 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5005 u102 102),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1588,Z6753,Z1588,Z1588⟩,⟨Z2507,Z7245,Z2507,Z2507⟩,Z3694⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1853 100),Z6866,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2850 u56 56),Z7436,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5644 u56 56) u120 120),Z976,Z976⟩,⟨(R Z2159 u58 58),Z7042,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z362 71),Z4642,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R (R Z5872 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z7159,Z2402,Z2402⟩,⟨Z3546,Z7770,Z3546,Z3546⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5058 u84 84) u86 86) u91 91),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1640,(R Z6783 u28 28),Z1640,Z1640⟩,⟨Z2620,Z7272,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1869 100),(R Z6891 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2944 57),Z7470,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4166 u84 84) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1984 7),Z6915,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z7508,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z263,(R Z4516 u102 102),Z263,Z263⟩,⟨(R Z1097 u30 30),(R Z5754 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2213,Z7076,Z2213,Z2213⟩,⟨Z3386,Z7677,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4723 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z6715,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,Z7202,Z2437,Z2437⟩,⟨Z3610,Z7852,Z3610,Z3610⟩⟩,⟨⟨Z654,(R (R Z5100 u84 84) u91 91),Z654,Z654⟩,⟨Z1718,Z6811,Z1718,Z1718⟩,⟨Z2662,Z7334,Z2662,Z2662⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z879 26),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2021 71),Z6955,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7548,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4563,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7104,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3452,Z7722,Z3452,Z3452⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4929 u86 86),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1559,Z6737,Z1559,Z1559⟩,⟨(R Z2477 u64 64),Z7223,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3649⟩,⟨⟨Z705,(R (R (R Z5159 u84 84) u107 107) u114 114),Z705,Z705⟩,⟨(R Z1790 u36 36),(R Z6841 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u118 (R u117 Z2749 117) 118),Z7400,(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4346 u91 91) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R (R (R Z5574 u56 56) u114 114) u120 120),Z940,Z940⟩,⟨(R u57 Z2097 57),Z7003,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7590 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4602 u107 107),Z334,Z334⟩,⟨(R Z1207 u56 56),(R (R Z5836 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2347 u125 125),(R Z7135 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3515,(R Z7752 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5018 u56 56) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1600 u91 91),Z6758,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2522 57),(R Z7251 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5216 u86 86) u91 91) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1857 100),Z6873,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2864 117),Z7440,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4396,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5709 u102 102),Z983,Z983⟩,⟨Z2164,Z7047,Z2164,Z2164⟩,⟨Z3341,Z7623,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R Z4651 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6055,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2407,Z7163,Z2407,Z2407⟩,⟨Z3564,Z7782,Z3564,Z3564⟩⟩,⟨⟨Z621,(R (R Z5063 u84 84) u86 86),Z621,Z621⟩,⟨(R (R Z1656 u94 94) u128 128),Z6789,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2635,Z7279,Z2635,Z2635⟩,Z3762⟩,⟨⟨Z794,(R (R (R (R Z5300 u56 56) u86 86) u114 114) u120 120),Z794,Z794⟩,⟨(R Z1894 u53 53),Z6895,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7477,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5464 u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z6922 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z7516,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z270,(R Z4527 u102 102),Z270,Z270⟩,⟨(R u7 Z1132 7),Z5761,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2246 12),Z7084,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3425,(R Z7692 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z436,Z4730,Z436,Z436⟩,⟨Z1485,Z6719,Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z7207,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3615⟩,⟨⟨(R Z676 u30 30),(R Z5120 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1736 u36 36),Z6815,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2666,Z7347,Z2666,Z2666⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4314 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5498 u91 91) u114 114),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2052 u36 36),Z6965,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7559,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4579 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5801 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z7113,Z2310,Z2310⟩,⟨Z3469,(R Z7735 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z497 12),(R Z4956 u91 91),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1571,Z6744,Z1571,Z1571⟩,⟨Z2487,Z7231,Z2487,Z2487⟩,Z3665⟩,⟨⟨(R u7 Z714 7),(R (R Z5172 u84 84) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1845 100),(R Z6845 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2761 117),Z7408,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5605 u56 56) u102 102) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 Z2119 121),Z7023,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4614 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5844 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2358 62),Z7146,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3522,(R Z7759 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z557 12),Z5035,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1605 u91 91),Z6763,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,(R Z7255 u28 28),Z2576,Z2576⟩,Z3724⟩,⟨⟨(R u71 Z751 71),(R Z5234 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1861 100),Z6882,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2869,(R Z7447 u28 28),Z2869,Z2869⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4412 u56 56) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R (R Z5723 u102 102) u107 107),Z1023,Z1023⟩,⟨(R (R Z2185 u110 110) u122 122),Z7054,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3355,Z7631,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4663 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,Z6107,Z1361,Z1361⟩,⟨Z2413,Z7182,Z2413,Z2413⟩,⟨Z3570,Z7804,Z3570,Z3570⟩⟩,⟨⟨Z628,(R (R Z5068 u84 84) u86 86),Z628,Z628⟩,⟨(R u1 Z1663 1),Z6795,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z7283,Z2646,Z2646⟩,Z3776⟩,⟨⟨Z804,(R (R (R Z5310 u56 56) u86 86) u120 120),Z804,Z804⟩,⟨(R u117 Z1914 117),Z6899,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2961 121),Z7483,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4138 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u76 76),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,⟨(R u57 Z3019 57),Z7494,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2196,Z7064,Z2196,Z2196⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6359,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2425,Z7193,Z2425,Z2425⟩,⟨Z3589,Z7830,Z3589,Z3589⟩⟩,⟨⟨Z641,(R (R (R Z5091 u84 84) u91 91) u102 102),Z641,Z641⟩,⟨(R u65 Z1689 65),Z6802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7295,Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4186 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z5476 u91 91) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),Z6934,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7525 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4550 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1143 7),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2255 12),Z7091,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3439,Z7706,Z3439,Z3439⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4911 u84 84),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6727,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,Z7213,Z2454,Z2454⟩,Z3632⟩,⟨⟨Z683,(R (R Z5141 u84 84) u102 102),Z683,Z683⟩,⟨Z1765,Z6825,Z1765,Z1765⟩,⟨(R (R Z2687 u36 36) u56 56),Z7377,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z5516,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u100 Z2074 100),Z6981,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),Z4588,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1183,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1183,Z1183⟩,⟨Z2332,(R Z7128 u28 28),Z2332,Z2332⟩,⟨Z3498,(R Z7742 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨Z1581,Z6750,Z1581,Z1581⟩,⟨(R (R Z2503 u110 110) u128 128),Z7242,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),(R (R Z5182 u84 84) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1850 100),Z6857,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2847 u53 53) u56 56),Z7419,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z5633,Z971,Z971⟩,⟨Z2149,Z7039,Z2149,Z2149⟩,⟨Z3323,Z7606,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z4630,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2367 62),Z7155,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3533,(R Z7765 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5048 u56 56) u120 120),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6775,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7262,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3750⟩,⟨⟨(R u12 Z770 12),(R (R Z5271 u86 86) u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1866 100),Z6888,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4156 u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1949 u54 54),Z6910,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z3030 57),Z7498,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1079,Z1079⟩,⟨Z2207,Z7071,Z2207,Z2207⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6563 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2430,Z7199,Z2430,Z2430⟩,⟨Z3606,Z7844,Z3606,Z3606⟩⟩,⟨⟨Z651,(R (R (R Z5096 u84 84) u91 91) u114 114),Z651,Z651⟩,⟨(R u65 Z1701 65),Z6807,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7322 u28 28),Z2659,Z2659⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4228 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z873 26),(R (R Z5482 u91 91) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2016 71),Z6947,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3117,(R Z7529 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z314 7),Z4559,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R Z7097 u28 28),Z2280,Z2280⟩,⟨Z3446,Z7719,Z3446,Z3446⟩⟩,⟨⟨Z484,(R (R (R Z4918 u56 56) u84 84) u120 120),Z484,Z484⟩,⟨Z1554,Z6733,Z1554,Z1554⟩,⟨Z2463,Z7220,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5151 u84 84) u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1787 u36 36),Z6835,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2700 100),Z7387,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5558 u107 107),Z926,Z926⟩,⟨(R u57 Z2089 57),(R Z6996 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,Z7586,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z331 71),(R Z4596 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5827 u114 114),Z1203,Z1203⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7132 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5010 u102 102),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1589,(R Z6754 u28 28),Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z7246,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1854 100),Z6869,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2851 u53 53),Z7437,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z5646,Z977,Z977⟩,⟨(R Z2160 u58 58),(R Z7043 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3333,Z7618,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),Z4646,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5963,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2403,Z7160,Z2403,Z2403⟩,⟨Z3547,Z7776,Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R Z5059 u84 84) u86 86),Z599,Z599⟩,⟨Z1649,Z6784,Z1649,Z1649⟩,⟨Z2623,Z7273,Z2623,Z2623⟩,Z3757⟩,⟨⟨Z782,(R (R (R Z5289 u56 56) u86 86) u120 120),Z782,Z782⟩,⟨(R u100 Z1870 100),Z6892,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2945 57),Z7474,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4168 u84 84) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R (R Z5459 u91 91) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7509,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,(R (R Z4520 u102 102) u107 107),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5755 u107 107) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4724 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z6716,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z7203,Z2441,Z2441⟩,Z3611⟩,⟨⟨Z657,(R (R Z5101 u84 84) u91 91),Z657,Z657⟩,⟨Z1729,Z6812,Z1729,Z1729⟩,⟨Z2663,Z7337,Z2663,Z2663⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4242 u56 56) u86 86) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z882 26),(R Z5493 u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2022 71),Z6957,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u122 122),Z7549,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5796 u107 107) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z7105,Z2295,Z2295⟩,⟨Z3454,Z7723,Z3454,Z3454⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4931 u86 86) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1560,(R Z6738 u28 28),Z1560,Z1560⟩,⟨(R Z2479 u64 64),Z7224,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3651⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R Z6842 u28 28),Z1791,Z1791⟩,⟨(R u118 (R u117 Z2751 117) 118),(R Z7401 u28 28),(R u118 (R u117 Z2751 117) 118),(R u118 (R u117 Z2751 117) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4350 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z5580,Z941,Z941⟩,⟨(R u57 Z2099 57),Z7010,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7591 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4604 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5838 u114 114),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u62 Z2351 62),(R Z7136 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3517,(R Z7753 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z551 12),(R Z5022 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1601 u91 91),Z6760,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2530 u53 53),(R Z7252 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3715⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5219 u56 56) u86 86) u91 91) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1858 100),Z6876,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2865 117),Z7442,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨Z986,(R Z5710 u102 102),Z986,Z986⟩,⟨Z2171,Z7049,Z2171,Z2171⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z367 71),(R Z4652 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6059,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2408,Z7167,Z2408,Z2408⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩,⟨⟨Z623,(R (R Z5065 u84 84) u86 86),Z623,Z623⟩,⟨(R Z1657 u128 128),Z6790,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2642,Z7280,Z2642,Z2642⟩,Z3763⟩,⟨⟨Z798,(R (R Z5301 u86 86) u114 114),Z798,Z798⟩,⟨(R Z1895 u53 53),Z6896,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2955 121),Z7478,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5467 u91 91) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z6923,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7518,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z271,(R Z4528 u102 102),Z271,Z271⟩,⟨(R u7 Z1135 7),(R Z5762 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R Z7085 u28 28),Z2248,Z2248⟩,⟨Z3427,(R Z7693 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z440,Z4732,Z440,Z440⟩,⟨Z1487,Z6723,Z1487,Z1487⟩,⟨(R Z2450 u107 107),Z7208,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3616⟩,⟨⟨(R Z677 u30 30),(R (R Z5121 u84 84) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1738 u36 36),Z6816,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2668,(R Z7356 u28 28),Z2668,Z2668⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6969,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7561,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4580 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2316,(R Z7118 u28 28),Z2316,Z2316⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u12 Z499 12),(R Z4959 u91 91),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1574,Z6745,Z1574,Z1574⟩,⟨Z2489,Z7232,Z2489,Z2489⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R Z6846 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2764 117),Z7409,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5614 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z7024,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z4618 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5850 u56 56) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2360 62),Z7147,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3524,(R Z7760 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z559 12),Z5037,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1606,Z6764,Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7256 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z754,(R (R Z5241 u86 86) u114 114),Z754,Z754⟩,⟨(R u100 Z1862 100),Z6884,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2876 u120 120),(R Z7448 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4414,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,(R Z5725 u102 102),Z1044,Z1044⟩,⟨(R (R Z2187 u110 110) u122 122),Z7055,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨Z386,(R (R Z4664 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1363 u28 28),Z6111,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,Z7184,Z2415,Z2415⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩,⟨⟨Z629,(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),Z629,Z629⟩,⟨(R u1 Z1666 1),(R Z6796 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z7287,Z2648,Z2648⟩,Z3778⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5311 u56 56) u86 86) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1919 u102 102),Z6900,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2962 121),Z7484,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4122 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u76 76),(R Z5430 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7495,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5736 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z7068,Z2198,Z2198⟩,⟨Z3376,Z7661,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4698 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6363 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2426,Z7195,Z2426,Z2426⟩,⟨Z3591,Z7831,Z3591,Z3591⟩⟩,⟨⟨Z646,(R (R (R Z5093 u84 84) u91 91) u107 107),Z646,Z646⟩,⟨(R u65 Z1692 65),Z6803,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7301,Z2656,Z2656⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4220 u86 86) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z6935,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3105,(R Z7526 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4554 u107 107),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2258 12),Z7092,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3441,Z7712,Z3441,Z3441⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4913 u84 84),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6729,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2455,Z7216,Z2455,Z2455⟩,Z3633⟩,⟨⟨Z689,(R (R (R Z5142 u84 84) u102 102) u114 114),Z689,Z689⟩,⟨Z1777,(R Z6829 u28 28),Z1777,Z1777⟩,⟨(R (R Z2689 u36 36) u56 56),Z7383,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4334 u91 91) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5546,Z917,Z917⟩,⟨(R (R Z2080 u102 102) u120 120),Z6986,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3232 u64 64),Z7581,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4590 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R Z5817 u114 114),Z1184,Z1184⟩,⟨Z2334,(R Z7129 u28 28),Z2334,Z2334⟩,⟨Z3500,(R Z7743 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4982 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1582,Z6751,Z1582,Z1582⟩,⟨(R (R Z2504 u110 110) u128 128),Z7243,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),Z6858,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7421,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4383,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z5635 u56 56) u120 120),Z973,Z973⟩,⟨Z2151,Z7040,Z2151,Z2151⟩,⟨Z3325,Z7612,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4639 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5866 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),Z7156,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3534,(R Z7766 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5054 u56 56) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1637,Z6779,Z1637,Z1637⟩,⟨Z2613,Z7266,Z2613,Z2613⟩,Z3753⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5279 u86 86) u107 107) u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1867 100),Z6889,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2942 57),Z7457,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4158 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z821 1),(R (R Z5456 u91 91) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z7499,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4466,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5752 u102 102),Z1082,Z1082⟩,⟨Z2210,(R Z7072 u28 28),Z2210,Z2210⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,⟨Z2431,Z7200,Z2431,Z2431⟩,⟨Z3608,Z7846,Z3608,Z3608⟩⟩,⟨⟨Z652,(R (R Z5097 u84 84) u91 91),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z6808 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z7326,Z2660,Z2660⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4230 u86 86) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z875 26),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2018 71),(R Z6949 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7530 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4560,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5788,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2282 100),Z7101,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3447,Z7720,Z3447,Z3447⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4926 u86 86) u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1557,Z6734,Z1557,Z1557⟩,⟨Z2472,Z7221,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1788 u36 36),Z6837,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7392,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4342 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z5565,Z935,Z935⟩,⟨(R u57 Z2091 57),(R Z6997 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3256,(R Z7588 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4598 u107 107) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R (R Z5829 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7133 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,(R Z7750 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z547 12),(R Z5015 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1594,Z6755,Z1594,Z1594⟩,⟨(R u57 Z2516 57),(R Z7248 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R (R Z5209 u86 86) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1855 100),Z6870,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2862 117),Z7438,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R (R Z5650 u56 56) u120 120),Z980,Z980⟩,⟨(R Z2161 u58 58),Z7044,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3337,Z7619,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),Z4648,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u26 Z1296 26),Z6031,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2404,Z7161,Z2404,Z2404⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩,⟨⟨Z609,(R (R Z5060 u84 84) u86 86),Z609,Z609⟩,⟨(R (R Z1654 u94 94) u128 128),Z6786,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2629,Z7274,Z2629,Z2629⟩,Z3759⟩,⟨⟨Z787,(R (R Z5292 u86 86) u114 114),Z787,Z787⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7475,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z6919,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R Z7512 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,(R Z4522 u102 102),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2243,Z7080,Z2243,Z2243⟩,⟨Z3390,(R Z7690 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4726 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z6717,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,Z7204,Z2443,Z2443⟩,Z3613⟩,⟨⟨Z663,(R (R Z5109 u84 84) u114 114),Z663,Z663⟩,⟨(R Z1734 u36 36),Z6813,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2664,Z7338,Z2664,Z2664⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z884 26),(R (R Z5494 u91 91) u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2023 71),Z6959,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7552,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2297,(R Z7108 u28 28),Z2297,Z2297⟩,⟨Z3456,Z7727,Z3456,Z3456⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4953 u91 91),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1566,Z6739,Z1566,Z1566⟩,⟨(R Z2480 u64 64),Z7225,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3661⟩,⟨⟨(R u7 Z710 7),(R Z5165 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1797 100),(R Z6843 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u117 Z2755 117) 118),Z7405,(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4352 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R Z5584 u56 56) u120 120),Z942,Z942⟩,⟨(R u121 Z2115 121),Z7016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7592 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5840 u56 56) u114 114) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2354 62),Z7139,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3519,(R Z7754 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1602 u91 91),Z6761,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7253 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3716⟩,⟨⟨(R u71 Z748 71),(R (R Z5220 u86 86) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1859 100),Z6878,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2866 117),(R Z7444 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4054 u86 86)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4410 u56 56) u120 120),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z989,(R (R (R Z5714 u56 56) u102 102) u120 120),Z989,Z989⟩,⟨Z2177,Z7050,Z2177,Z2177⟩,⟨Z3352,Z7627,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z368 71),Z4654,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6079,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2411,Z7170,Z2411,Z2411⟩,⟨Z3568,Z7791,Z3568,Z3568⟩⟩,⟨⟨Z625,(R (R Z5066 u84 84) u86 86),Z625,Z625⟩,⟨(R (R Z1658 u94 94) u128 128),Z6791,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2643,Z7281,Z2643,Z2643⟩,Z3767⟩,⟨⟨Z799,(R (R Z5302 u86 86) u114 114),Z799,Z799⟩,⟨(R Z1897 u53 53),Z6897,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2956 121),Z7479,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z6926,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7520,Z3071,Z3071⟩⟩,⟨⟨(R Z294 u86 86),(R Z4536 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1137 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2249 12),Z7088,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3428,(R Z7694 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4904 u84 84) u86 86),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1490,Z6724,Z1490,Z1490⟩,⟨Z2451,Z7209,Z2451,Z2451⟩,Z3617⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 Z1740 100),Z6817,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2670,(R Z7358 u28 28),Z2670,Z2670⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4318 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5502 u91 91),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6975,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u62 Z3182 62),Z7564,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5806 u107 107) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2318,Z7122,Z2318,Z2318⟩,⟨Z3472,(R Z7737 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4960 u91 91) u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1577,Z6746,Z1577,Z1577⟩,⟨Z2498,(R Z7238 u28 28),Z2498,Z2498⟩,Z3675⟩,⟨⟨(R u7 Z719 7),(R (R Z5178 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1847 100),Z6849,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7412,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4362 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),Z7025,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4620 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5851 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u62 Z2362 62),Z7148,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3527,(R Z7761 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5039 u56 56) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1614,Z6766,Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z7258,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3735⟩,⟨⟨Z758,(R (R Z5260 u86 86) u102 102),Z758,Z758⟩,⟨(R u100 Z1863 100),Z6885,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2938 57),(R Z7449 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4068⟩⟩,⟨⟨⟨Z194,Z4418,Z194,Z194⟩,⟨(R Z1046 u53 53),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7056,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z6195 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2418,Z7188,Z2418,Z2418⟩,⟨Z3574,Z7818,Z3574,Z3574⟩⟩,⟨⟨Z631,(R (R Z5071 u84 84) u86 86),Z631,Z631⟩,⟨(R u1 Z1672 1),Z6799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z7288,Z2649,Z2649⟩,Z3780⟩,⟨⟨(R Z806 u76 76),(R Z5312 u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1925,Z6901,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7486,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4154 u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5436 u91 91),Z811,Z811⟩,⟨Z1939,(R Z6907 u28 28),Z1939,Z1939⟩,⟨(R u57 Z3021 57),Z7496,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4458 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2200,Z7069,Z2200,Z2200⟩,⟨Z3378,Z7667,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4699 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6379,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2427,Z7196,Z2427,Z2427⟩,⟨Z3593,Z7834,Z3593,Z3593⟩⟩,⟨⟨Z647,(R (R Z5094 u84 84) u91 91),Z647,Z647⟩,⟨(R u65 Z1698 65),Z6804,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7308,Z2657,Z2657⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4224 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5480 u91 91) u107 107),Z859,Z859⟩,⟨(R u71 Z2012 71),Z6940,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3106,(R Z7527 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z302 7),(R Z4556 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5782,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2261 12),Z7093,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,Z7715,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z459 26),(R Z4914 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1499 u125 125),Z6731,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,(R Z7217 u28 28),Z2459,Z2459⟩,Z3635⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1779,Z6832,Z1779,Z1779⟩,⟨(R Z2690 u36 36),Z7384,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4336 u91 91) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,(R (R Z5548 u56 56) u120 120),Z921,Z921⟩,⟨Z2083,Z6988,Z2083,Z2083⟩,⟨(R Z3234 u64 64),Z7582,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4592 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5820 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2336,(R Z7130 u28 28),Z2336,Z2336⟩,⟨Z3501,(R Z7744 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5004 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1583,Z6752,Z1583,Z1583⟩,⟨(R (R Z2506 u110 110) u128 128),Z7244,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3692⟩,⟨⟨(R u71 Z733 71),(R Z5186 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1852 100),Z6863,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7428,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R (R (R Z5640 u56 56) u114 114) u120 120),Z974,Z974⟩,⟨(R Z2157 u58 58),Z7041,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3326,Z7614,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4640 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R Z5867 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z7158,Z2401,Z2401⟩,⟨Z3545,(R Z7768 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5055 u56 56) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1638,Z6780,Z1638,Z1638⟩,⟨Z2619,Z7267,Z2619,Z2619⟩,Z3754⟩,⟨⟨Z774,(R (R Z5280 u86 86) u107 107),Z774,Z774⟩,⟨(R u100 Z1868 100),Z6890,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2943 57),Z7462,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4162 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5457 u91 91) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z6912,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7506,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R Z4515 u102 102),Z247,Z247⟩,⟨Z1088,(R Z5753 u107 107),Z1088,Z1088⟩,⟨Z2212,Z7073,Z2212,Z2212⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4722 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z6714,Z1461,Z1461⟩,⟨Z2435,Z7201,Z2435,Z2435⟩,⟨Z3609,Z7849,Z3609,Z3609⟩⟩,⟨⟨Z653,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z653,Z653⟩,⟨Z1712,Z6809,Z1712,Z1712⟩,⟨Z2661,Z7332,Z2661,Z2661⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4232 u86 86) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R Z5488 u91 91) u114 114),Z877,Z877⟩,⟨(R u71 Z2019 71),Z6953,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7533,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4562,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5790 u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2285 100),Z7103,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3449,Z7721,Z3449,Z3449⟩⟩,⟨⟨(R Z488 u76 76),(R Z4927 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1558,Z6735,Z1558,Z1558⟩,⟨(R Z2475 u64 64),Z7222,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3647⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5156 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1789 u36 36),(R Z6839 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u117 Z2748 117) 118),Z7398,(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4344 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R (R Z5569 u56 56) u120 120),Z938,Z938⟩,⟨(R u57 Z2095 57),(R Z6998 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,(R Z7589 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4600 u107 107) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R (R Z5835 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7134 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3509,(R Z7751 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z548 12),Z5016,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1595,Z6757,Z1595,Z1595⟩,⟨(R u57 Z2521 57),(R Z7250 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R (R Z5215 u86 86) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1856 100),Z6871,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2863 117),Z7439,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4394,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5651 u56 56) u120 120),Z982,Z982⟩,⟨(R Z2162 u58 58),Z7046,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z365 71),(R Z4650 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6047,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2406,Z7162,Z2406,Z2406⟩,⟨Z3563,Z7779,Z3563,Z3563⟩⟩,⟨⟨Z620,(R (R (R Z5062 u84 84) u86 86) u102 102),Z620,Z620⟩,⟨(R (R Z1655 u94 94) u128 128),Z6787,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,Z7278,Z2632,Z2632⟩,Z3760⟩,⟨⟨Z788,(R Z5293 u86 86),Z788,Z788⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z7476,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4172 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5462 u91 91) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7515,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R Z4524 u102 102),Z269,Z269⟩,⟨Z1129,(R Z5759 u107 107),Z1129,Z1129⟩,⟨Z2245,Z7082,Z2245,Z2245⟩,⟨Z3424,(R Z7691 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4727 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6718,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2448 u107 107),(R Z7205 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3614⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1735 u36 36),Z6814,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z7340,Z2665,Z2665⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R (R Z4244 u56 56) u86 86) u120 120),Z35,Z35⟩,⟨Z887,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z887,Z887⟩,⟨Z2030,(R Z6961 u28 28),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7558,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4578 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5800 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2306,Z7112,Z2306,Z2306⟩,⟨Z3458,(R Z7734 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z493,(R (R Z4955 u91 91) u102 102),Z493,Z493⟩,⟨Z1569,Z6742,Z1569,Z1569⟩,⟨Z2485,Z7227,Z2485,Z2485⟩,Z3663⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),(R Z6844 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2757 117),Z7407,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5586,Z943,Z943⟩,⟨(R u121 Z2117 121),Z7022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7593 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5842 u114 114),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u62 Z2356 62),Z7141,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3521,(R Z7755 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z555 12),Z5029,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1604 u91 91),Z6762,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7254 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R (R Z5229 u86 86) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1860 100),Z6881,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2868,(R Z7446 u28 28),Z2868,Z2868⟩,(R Z4056 u86 86)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4411 u56 56) u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z994 u28 28),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7051,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3353,Z7630,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4662 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,Z6103,Z1358,Z1358⟩,⟨Z2412,(R Z7178 u28 28),Z2412,Z2412⟩,⟨Z3569,Z7792,Z3569,Z3569⟩⟩,⟨⟨Z626,(R (R (R Z5067 u84 84) u86 86) u114 114),Z626,Z626⟩,⟨Z1659,Z6793,Z1659,Z1659⟩,⟨Z2645,Z7282,Z2645,Z2645⟩,Z3775⟩,⟨⟨Z800,(R (R (R Z5304 u56 56) u86 86) u120 120),Z800,Z800⟩,⟨(R u117 Z1911 117),Z6898,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2957 121),Z7481,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5474 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z6932,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7522 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4543 u56 56) u102 102) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2252 12),Z7089,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3433,(R Z7695 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z4906 u84 84) u91 91),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6725,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z7210,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3619⟩,⟨⟨Z679,(R (R Z5138 u84 84) u102 102),Z679,Z679⟩,⟨(R u100 Z1753 100),Z6822,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2675,(R Z7359 u28 28),Z2675,Z2675⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4328 u91 91) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6976,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7568 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4586,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2319,Z7124,Z2319,Z2319⟩,⟨Z3475,(R Z7738 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1578,Z6748,Z1578,Z1578⟩,⟨(R (R Z2501 u110 110) u128 128),Z7240,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3677⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),Z6850,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2825,(R Z7413 u28 28),Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4366 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5626 u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2131 u107 107),Z7037,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z7599,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),Z4623,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2364 62),Z7152,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3530,(R Z7763 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z564 12),Z5041,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6772,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z7259,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3737⟩,⟨⟨Z768,(R (R (R Z5262 u86 86) u102 102) u114 114),Z768,Z768⟩,⟨(R u100 Z1864 100),Z6886,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2939 57),(R Z7450 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4078 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4430,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5732 u102 102) u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2191,(R Z7058 u28 28),Z2191,Z2191⟩,⟨Z3372,(R Z7646 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),Z4672,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z6211,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2420,Z7189,Z2420,Z2420⟩,⟨Z3575,Z7820,Z3575,Z3575⟩⟩,⟨⟨Z632,(R (R Z5072 u84 84) u86 86),Z632,Z632⟩,⟨(R u1 Z1675 1),Z6800,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,Z7293,Z2651,Z2651⟩,Z3782⟩,⟨⟨(R Z807 u76 76),(R (R Z5425 u91 91) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1928,Z6903,Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7490,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32032 ok32032)
