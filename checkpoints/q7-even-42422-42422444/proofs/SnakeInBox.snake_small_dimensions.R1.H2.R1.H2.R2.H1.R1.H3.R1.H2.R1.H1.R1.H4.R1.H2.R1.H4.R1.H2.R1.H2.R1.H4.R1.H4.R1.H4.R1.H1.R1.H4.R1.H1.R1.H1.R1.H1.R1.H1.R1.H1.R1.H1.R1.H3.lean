import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32875 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3514795) (lf 82468740972564) (lf 286725)) (node (lf 11208532105) (lf 83571340296216) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489772093574) (lf 1035930175990972474) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 1130500273559961622) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 954848891969896476) (lf 999881586957287446) (lf 112710479093893)) (node (lf 167133284016172) (lf 7896026213243641315372) (lf 167133284016172) (lf 167133284016172)) (node (lf 8707854107422429315212) (lf 126450951569472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 1130504672948715562) (lf 2056437) (lf 2056437))) (node (node (lf 31337759301641) (lf 963880280480464968) (lf 8781505956480817807402) (lf 31337759301641)) (node (lf 66524279136309) (lf 837768495193604148) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 9150566961834990714964) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040505) (lf 134705073340504) (lf 1040505) (lf 1040505))) (node (node (lf 778303) (lf 7379508360984463310872) (lf 778303) (lf 778303)) (node (lf 4362477601) (lf 1035927976698970166) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 1117024657439916144) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 891787499989942280) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3391851) (lf 90165859352596) (lf 1335435)) (node (lf 1342104577746755618) (lf 9150404801462079504412) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 57730333745221) (lf 1080973869248479296) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630361895557480490) (lf 1130504671874973722) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 927837190414745734) (lf 94567329153068) (lf 6789149504627947126816) (lf 927837190414745734)) (node (lf 12550840499) (lf 94565114052652) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 138000521101360) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349897) (lf 1008923973335646294) (lf 101162049798200) (lf 101715631349897)) (node (lf 16711622837) (lf 8412616116499787612212) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 981902374967394390) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 882780298318872584) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 8043618169236979400728) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 9150548930943806783542) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095008) (lf 1130507969201946632) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 882782497342128140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 108858631045140) (lf 9463472261)) (node (lf 1351106279510458404) (lf 900805695837372444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1026937269984591936) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648386740367253610) (lf 1103503965234642976) (lf 1648386740367253610) (lf 1648386740367253610))) (node (node (lf 945853788618670227) (lf 1035927978913873974) (lf 6789167522324991524902) (lf 945853788618670227)) (node (lf 1098981675520925874) (lf 9150566939844758159404) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972254741) (lf 9150620998433449492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 837755303000948874) (lf 1117018061242564708) (lf 891820484265033796) (lf 837755303000948874)) (node (lf 9224227824150620029082) (lf 9150566944242804670516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1035947769519194202) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 7305649318299359805448) (lf 3195157) (lf 3195157))) (node (node (lf 10773132750418740527108) (lf 7822320290746845429784) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 1035927978309894198) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727339076) (lf 1130488178260787212) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260747) (lf 7231817308207136849932) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13490004101) (lf 837753102903230488) (lf 6494019608349008805910) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 9150620974244193681436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1035947767908483136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161873) (lf 1130496976098770982) (lf 7584161873) (lf 7584161873))) (node (node (lf 118207768879251) (lf 109960223064128) (lf 8191210143922015158310) (lf 118207768879251)) (node (lf 101717107859607) (lf 819754092523339828) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1008918475173527628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 134703462678598) (lf 2056411) (lf 2056411))) (node (node (lf 121506840682637) (lf 6715317487938654404632) (lf 6980042832) (lf 121506840682637)) (node (lf 8523358271) (lf 1080962875072053300) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 9150621013826612281444) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7231979435594699227144) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 8412679151501408124952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229558448218178) (lf 102263037624378) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 108203214782563847118798918) (lf 137998775795732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 7010591487311040937996) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 882790193923571732) (lf 548899)) (node (lf 12416589989) (lf 6641602571436743295004) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964805) (lf 1116994970223198266) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1130514567211335702) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 6789149501329412243482) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 837764092986343468) (lf 16174686383) (lf 16174686383)) (node (lf 16040714443) (lf 131948912394304) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 31338296188949) (lf 109960223506504) (lf 8781541985277836836906) (lf 31338296188949)) (node (lf 35737953542169) (lf 963869282075672628) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 1008922873220038740) (lf 53332287348809) (lf 53332287348809)) (node (lf 991345) (lf 134706147213416) (lf 991345) (lf 991345))) (node (node (lf 53328528777241) (lf 9150395792063801491480) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 100064014368822) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 1130485978969063432) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 74773770665992) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3539307) (lf 96762392346644) (lf 1597603)) (node (lf 102816082665643) (lf 918820090991345692) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 963882476215304256) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 1130514567479771162) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 954862086109429812) (lf 7010555471708161441828) (lf 10805715081)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 9150548940839411433544) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 1130534360165761072) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165338640520) (lf 1026940571136852058) (lf 882809985938522174) (lf 101165338640520)) (node (lf 1531963) (lf 8265060178308352278580) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173128) (lf 9150611998930776129622) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3178761) (lf 74773770174472) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 900803493190172696) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 9150566945342316298294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1103492968507588616) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 76971719688204) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 5906235412) (lf 13221601413)) (node (lf 97318390292645) (lf 8265096193911231774748) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188956235) (lf 1117009263874179136) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507192058031) (lf 1103483074781839396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 1116992772475125814) (lf 8191120071929467584550) (lf 46731190542357)) (node (lf 1499191) (lf 8486529189186280128556) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 1080973870188331080) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147481) (lf 138001460822078) (lf 8121147481) (lf 8121147481))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 107759119564868) (lf 1286173)) (node (lf 12685107381) (lf 9150593965840568942644) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 1080983765792981082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7010510420318724866056) (lf 3277079) (lf 3277079))) (node (node (lf 12148056227) (lf 9150485864056349065240) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 9150666024534118629430) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 1130500272888872972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 7010501415318493364236) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7379382255801213173892) (lf 954846693215076376) (lf 7010591492808599076886) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 1116978477951549468) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104460) (lf 119855223881792) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175186156) (lf 1130507971215212582) (lf 16175186156) (lf 16175186156))) (node (node (lf 963853893275631750) (lf 117657073008704) (lf 909818391173873702) (lf 963853893275631750)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 1026932873683042380) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056381) (lf 138001997692998) (lf 2056381) (lf 2056381))) (node (node (lf 8117414157133615939724) (lf 702645113209454616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015844192430) (lf 7822257256844736544822) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 9150666049822886068324) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 855758701897170952) (lf 3162411) (lf 3162411))) (node (node (lf 161635054829607) (lf 8855419023669752184856) (lf 161635054829607) (lf 161635054829607)) (node (lf 113812943986883) (lf 918836585679126586) (lf 113812943986883) (lf 113812943986883)) (node (lf 127008828350631) (lf 138000520839188) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 855760901994168332) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 855771894291628052) (lf 1204357)) (node (lf 828759099600830600) (lf 6715425576528734748700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 918844280247222336) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1130525562327777302) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187975) (lf 94567328645164) (lf 8781397861293667696666) (lf 1187975)) (node (lf 16174686353) (lf 900814488306450476) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395977) (lf 131949851967552) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 48932092846101) (lf 1080976070084001868) (lf 7305766438277950718008) (lf 48932092846101)) (node (lf 11511308769138242404376) (lf 1035926877187342388) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 48934106505241) (lf 9150621005030519259220) (lf 48934106505241) (lf 48934106505241)) (node (lf 925761) (lf 7231754255613330292744) (lf 925761) (lf 925761))) (node (node (lf 123705863938201) (lf 7379517368183718068248) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 8486421108292781178934) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 1130493675550572552) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 693631310173995020) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 882809985133166612) (lf 1409359877)) (node (lf 837765199746654346) (lf 1008892084880932892) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 110514274869385) (lf 1035940071326974016) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994217999302828) (lf 134700510019610) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 98965107064884) (lf 7305793448880598712356) (lf 1204243)) (node (lf 31339638579237) (lf 918828890439909420) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 9150593976835685220424) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 134702523088952) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959660571) (lf 1117012563684425818) (lf 8191246185913173721150) (lf 3959660571)) (node (lf 1414164371814563866) (lf 7896161325630509187124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103972048137830297449857048) (lf 117656200757334) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 981868287690801176) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1008906380545622070) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 134699301928968) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 6051207673089068548108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7010456384819777716246) (lf 1368199)) (node (lf 103915460059277) (lf 963856090620674076) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410282221763) (lf 1026938369496236096) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436039342) (lf 1130514568150859812) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 83417800140907063963435012) (lf 963872584167505978) (lf 7231952430489609371686) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 8855473077860397006892) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 954875279644983372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8120901689) (lf 134703328395332) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888187405) (lf 136348770959466) (lf 108858631127110) (lf 18143888187405)) (node (lf 12685058205) (lf 1026919679543509044) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 9150612004428334268512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 6789167505832317108232) (lf 3375389) (lf 3375389))) (node (node (lf 11611185285) (lf 918817895323631640) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 918836583665762362) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 1103490769752735756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211601) (lf 8191093036038052151308) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1663115) (lf 83571944439832) (lf 8191210135125922136086) (lf 1663115)) (node (lf 16040452267) (lf 7896017206044386557996) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 1080987063388209216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175169712) (lf 134701315129382) (lf 16175169712) (lf 16175169712))) (node (node (lf 1253401) (lf 126453166161984) (lf 7010555475006696325162) (lf 1253401)) (node (lf 9076653869361651925158) (lf 8855256909476329340980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 112158642618444) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 1130525565817438282) (lf 1941725) (lf 1941725))) (node (node (lf 270359) (lf 7822194189957278826520) (lf 270359) (lf 270359)) (node (lf 105015844192430) (lf 9150422830154240180278) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825498701911) (lf 1117019159479009382) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 7453367386077380771848) (lf 3457325) (lf 3457325))) (node (node (lf 12282355879) (lf 8855446045267516456984) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 954865384040333370) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 134705073340436) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 891789699013197836) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1071944679626637332) (lf 1204359)) (node (lf 101166882275464) (lf 9150395794262824747036) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 1008916274136809536) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 1130493676758532122) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 855768597501820954) (lf 1695883)) (node (lf 3959857203) (lf 981879282807078956) (lf 3959857203) (lf 3959857203)) (node (lf 1513262256791060552) (lf 8486421118188385828936) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1859763) (lf 1130504673351368752) (lf 1859763) (lf 1859763))) (node (node (lf 84628054252200188107210772) (lf 1008922873824018516) (lf 8781541992974418231352) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 98964502741044) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 9150666041026793046100) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 675614712372822024) (lf 3195139) (lf 3195139))) (node (node (lf 1008894837687255184) (lf 8855256894083166552088) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 7896161326730020814902) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 1130500272620437512) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 765688905285664780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 107757508788244) (lf 2483134469)) (node (lf 26941055131685) (lf 1080949679992602652) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490503816) (lf 112158642372672) (lf 13490503816) (lf 13490503816)) (node (lf 69826572574823) (lf 1130500274231050272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 98965375664180) (lf 8781532974780047196196) (lf 12013723795)) (node (lf 1387137825643986964) (lf 954857687458938924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 9150611991234194735176) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 134702523285560) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 1117015861950873696) (lf 104460584615998) (lf 102814874558611)) (node (lf 105015911276699) (lf 9150539922645040398388) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1008926171754922074) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 7010456377123196321800) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 83569997774872) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1026920779055136822) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 1130534357481406472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490121) (lf 7453160222693544607756) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1188989885655097348) (lf 810731504870522904) (lf 6493992586751244533782) (lf 1188989885655097348)) (node (lf 6936768500368374268044) (lf 1008892086894460956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981896882577490058) (lf 1117010363385823296) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856913489) (lf 1130525563267301412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691192343) (lf 102263910383674) (lf 828753596807315494) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 1116987273641803820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775720983) (lf 981896877409255500) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437688) (lf 1130534361507938372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279039888305586188) (lf 136348502573176) (lf 8781650087062056714310) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 1035926878798266420) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 9150666047623862812768) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7305703361494888349704) (lf 3195173) (lf 3195173))) (node (node (lf 15369281669) (lf 8855392002071987912728) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 1035930175722225722) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616135) (lf 1103503963892465676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1207006483456303108) (lf 819740903148535836) (lf 891795195497594902) (lf 1207006483456303108)) (node (lf 1450033) (lf 9150395803058917769260) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 125351439925312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 137999850209318) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 136348770959424) (lf 7231979454286396899370) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7896044232040197341236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 8412679184486756958292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523735135) (lf 138003608223824) (lf 8523735135) (lf 8523735135))) (node (node (lf 516123) (lf 774702707247513624) (lf 516123) (lf 516123)) (node (lf 4362592305) (lf 963870381587300406) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357932669026390) (lf 1117019159881777254) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3244337) (lf 7453376393276635529224) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 8855473066865280729112) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 9150566947541339553850) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108012517094375590) (lf 1130488178931875862) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 693636807732150292) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 82469277843476) (lf 548869)) (node (lf 12416589991) (lf 9150666008041444212760) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489704943750) (lf 8855473085556978401338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 1130504671606538262) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 1071939182069088278) (lf 112711552966797)) (node (lf 167133284139057) (lf 819749697295401004) (lf 167133284139057) (lf 167133284139057)) (node (lf 1062970472097415308) (lf 1080990361923141696) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 1130507971483648042) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 1008916276754251848) (lf 7453367404769078444074) (lf 48929945346057)) (node (lf 35737953558553) (lf 900818886352961588) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 981901275455766612) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040497) (lf 16442523736) (lf 1040497) (lf 1040497))) (node (node (lf 1318945) (lf 7527082313574408159256) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 100062672191542) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1008928926708973774) (lf 1103458883646619656) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424565) (lf 8781541966586139164680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3441003) (lf 999889283538255892) (lf 1597579)) (node (lf 1342130966025822242) (lf 819740902544556060) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 48933166948361) (lf 1117002666804314176) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 1130507970409906202) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 837768496066019380) (lf 999887084515426336) (lf 9731940489)) (node (lf 12148170915) (lf 1080958476085624876) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 9150539933640156676168) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 138000521166896) (lf 2007253) (lf 2007253))) (node (node (lf 828750302635278472) (lf 1035945571368353878) (lf 999900279326097464) (lf 828750302635278472)) (node (lf 136901614280857) (lf 9150485879449511854132) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287234073) (lf 8412724221582542372950) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 891787497707831304) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 837753100688637976) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 963870384271835190) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313184) (lf 1103489669972656136) (lf 15101313184) (lf 15101313184)) (node (lf 3178821) (lf 891789696731086860) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 111056043720724) (lf 11074084997)) (node (lf 1351106279510458380) (lf 8486421093999130017820) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979607107) (lf 1035944469373550656) (lf 58829979607107) (lf 58829979607107)) (node (lf 1648386740367253606) (lf 137999447556128) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 29138736029715) (lf 1035927979182309430) (lf 7010528451209908797478) (lf 29138736029715)) (node (lf 1098979476296319140) (lf 981879285223211052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522516036) (lf 1035937873914544200) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781943) (lf 134702925742142) (lf 16577781943) (lf 16577781943))) (node (node (lf 981870491076804746) (lf 125353654730852) (lf 891820485338775620) (lf 981870491076804746)) (node (lf 9224227824150619963546) (lf 981883683269722164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1080983764853407834) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 738665111585325064) (lf 3227925) (lf 3227925))) (node (node (lf 10773348923200854310916) (lf 7896107267041817853976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 1080963973644107830) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603338648727339044) (lf 1130491476795719692) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375437) (lf 7010483400919983849484) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10268844169) (lf 83572212367384) (lf 7010528442413815775254) (lf 10268844169)) (node (lf 8707709976289488437388) (lf 1035913684658733084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 119853881704512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161841) (lf 1130500274633703462) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782161559) (lf 109960491499584) (lf 855775195645329446) (lf 118209782161559)) (node (lf 105015642841255) (lf 7527091336166825705524) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 8486529206778466173004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 138001997561926) (lf 2056379) (lf 2056379))) (node (node (lf 846764701413228684) (lf 702645109048705048) (lf 1071978764487688286) (lf 846764701413228684)) (node (lf 69823216705591) (lf 1116991672091082804) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 1035953267077333092) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 8855401009271242670104) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 9150485882748046737466) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108203214755541699262988326) (lf 137999044263956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539285) (lf 828739304229896204) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1161964990027153412) (lf 3506533) (lf 84668301131796) (lf 1161964990027153412)) (node (lf 11879620745) (lf 774704902110019612) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 102263037968442) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 134700241387542) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980976582794) (lf 85771236130844) (lf 7010510430214329516058) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 8043618180232095678508) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 136347495776320) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233365) (lf 981896878281670732) (lf 7010591507102250238000) (lf 48930482233365)) (node (lf 66524816023605) (lf 981883680853590068) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 8486529211176512684116) (lf 66526963769431) (lf 66526963769431)) (node (lf 991329) (lf 138004682096744) (lf 991329) (lf 991329))) (node (node (lf 53330676293661) (lf 810731504266543128) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 122610177982670) (lf 1130488177992351752) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359031) (lf 999873890375893000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 855785088431357972) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 954848888547180572) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874249) (lf 981896874993221696) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 137999044706330) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 954862086377865268) (lf 828752498369429540) (lf 11879456905)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 963880279876485192) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 1130507972423172152) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278472) (lf 1035947770391609434) (lf 882809986475393086) (lf 828750302635278472)) (node (lf 34638576050203) (lf 8412634130898297126964) (lf 34638576050203) (lf 34638576050203)) (node (lf 103971162662587912732344344) (lf 1026938371241181270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 5903633718300100444168) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 918817891968090136) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 981884782781349942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 1130514566271811592) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 999876089398591500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 6979977236) (lf 13221798021)) (node (lf 103915728511147) (lf 8855392004271011168284) (lf 103915728511147) (lf 103915728511147)) (node (lf 1486246157188948034) (lf 116556688949312) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 131957436235982) (lf 1130504672546062372) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 29138736029701) (lf 100064887291958) (lf 8781415882289246978086) (lf 29138736029701)) (node (lf 34638441930791) (lf 9150611975841031946284) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 1117002667207360584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147449) (lf 1130534361105285182) (lf 8121147449) (lf 8121147449))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 909835983359918150) (lf 18143888236565)) (node (lf 12685107373) (lf 1008905281033994292) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1117012562812010586) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7305658325498614562824) (lf 3326231) (lf 3326231))) (node (node (lf 15369281699) (lf 900803496814116888) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 1080963974583681078) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 1103486371706159116) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 7231862344203410636812) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155211) (lf 963853892201398296) (lf 828744800714293270) (lf 1155211)) (node (lf 16040468655) (lf 6715425585324827770924) (lf 16040468655) (lf 16040468655)) (node (lf 1495237412451287052) (lf 1026943867054456896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 1103490771497566246) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7896026202252887867526) (lf 119856096297024) (lf 8781559997477323096102) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 9150621000632472748108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007277) (lf 1103512763877933126) (lf 2007277) (lf 2007277))) (node (node (lf 990895282651873420) (lf 6641602569237720039448) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819316918) (lf 7896044233139708969014) (lf 12819316918) (lf 12819316918)) (node (lf 1826911) (lf 1080989263351119972) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 855758702970912776) (lf 3195179) (lf 3195179))) (node (node (lf 1324114369164140578) (lf 9150566928849641881624) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 118210990497987) (lf 918836587021303866) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941383) (lf 134702925594644) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 7453367388276404027404) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 882793492458504212) (lf 1335429)) (node (lf 101166882275492) (lf 810733699129049116) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 954873077803057216) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 137998776467478) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433745) (lf 954857688331354156) (lf 7010591495007622332442) (lf 1433745)) (node (lf 1080961229026328720) (lf 918828887084367916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 136347898544192) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 134701583761450) (lf 2056403) (lf 2056403))) (node (node (lf 31338296188937) (lf 1117004867103031372) (lf 855785090176237624) (lf 31338296188937)) (node (lf 12416639157) (lf 98963160563764) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 1035944470984310868) (lf 66526426882073) (lf 66526426882073)) (node (lf 794689) (lf 7305541231908302716936) (lf 794689) (lf 794689))) (node (node (lf 123705863938193) (lf 7822239225953552613400) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 918834386655871030) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1103473177297993736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 720652908340871180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 104458973855764) (lf 2483101701)) (node (lf 837764100167843978) (lf 1026906483658850332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490503876) (lf 112157300195392) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 137999044902938) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1080962875944468532) (lf 882795692287361060) (lf 1543675923)) (node (lf 31339638464533) (lf 7896161321232462676012) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1008916276150272072) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 138001057972280) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 119856096591962) (lf 891817186803892286) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 8265096207105371308084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7453160220494521352200) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1008889885857677336) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1026920777712959542) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1130525561388253192) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 6272568601973985820684) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3383707) (lf 6789122477532624715798) (lf 1630343)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1035945568885194816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 134701180911652) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83418980732527781374738436) (lf 981886982677020730) (lf 7305739406784581795878) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 9150620983040286703660) (lf 34638307581975) (lf 34638307581975)) (node (lf 134155184283844) (lf 8265105227498765598796) (lf 134155184283844) (lf 134155184283844)) (node (lf 66527500640313) (lf 134703328460868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1279039888305635348) (lf 9329164394) (lf 999907975236354118) (lf 1279039888305635348)) (node (lf 12684992669) (lf 1035926877456089140) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 1026943868799320160) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 7010528434717234380808) (lf 3440925) (lf 3440925))) (node (node (lf 15369347237) (lf 7896161310237346398232) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 954865381221597242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1130512367516958732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 6789149493632830849036) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155085) (lf 83572212875288) (lf 7453367393773962166294) (lf 1155085)) (node (lf 12819226791) (lf 8043591158634331406380) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849485) (lf 1117015860944044096) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 137999850012710) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 9329000512) (lf 7010591503803715354666) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 9150404814656219037748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9150666036628746534988) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941693) (lf 138002266128458) (lf 1941693) (lf 1941693))) (node (node (lf 516129) (lf 7895981166252251250712) (lf 516129) (lf 516129)) (node (lf 35738356228145) (lf 900819985864589366) (lf 35738356228145) (lf 35738356228145)) (node (lf 8523620447) (lf 126452293779558) (lf 8523620447) (lf 8523620447)) (node (lf 3522861) (lf 882780299124572168) (lf 3522861) (lf 3522861))) (node (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 963872583295090746) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 16442523668) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 909804096448970764) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 855774093314916372) (lf 1335431)) (node (lf 101166882259080) (lf 810733703289798684) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852101) (lf 1026930672914726976) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130494776270176282) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 855768598575562778) (lf 1433735)) (node (lf 3959873587) (lf 1008900880973955116) (lf 3959873587) (lf 3959873587)) (node (lf 1513271052884082760) (lf 8855355999663247949896) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1728691) (lf 1130507971886301232) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 1117009264881107028) (lf 909828286778523704) (lf 88520954929289)) (node (lf 16711622839) (lf 7527172400960118521908) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1080980467258097748) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 693629111150739464) (lf 3219847) (lf 3219847))) (node (node (lf 123156108116120) (lf 9150404799263056248856) (lf 123156108116120) (lf 123156108116120)) (node (lf 14161633475) (lf 9150539923744552026166) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1103483072902791176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506491) (lf 792710503452540940) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 999906875724562452) (lf 4630618117)) (node (lf 26941055131661) (lf 1116978477548437532) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490487432) (lf 963886874261880896) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324327) (lf 1130507970812559392) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 837769595577647158) (lf 891802892078989348) (lf 14161207443)) (node (lf 1387139475112755220) (lf 9150548925446248644652) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 1026930674659786824) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1130534360702631992) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1117015862219309152) (lf 999903577189843006) (lf 120407060603027)) (node (lf 105015911211163) (lf 954862085505450036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 9150612001129799385178) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 7305604282303086018568) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 1080947480969347096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1035927976967716918) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 134699569807372) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 675616915288408076) (lf 3162443) (lf 3162443)))) (node (node (node (lf 145140366778372) (lf 810731505138958360) (lf 6789149499130388987926) (lf 145140366778372)) (node (lf 8707709976289488486564) (lf 9150611967044938924060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981897982089117834) (lf 117656200593472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 134701181108260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447000599) (lf 1080966174479351866) (lf 8191183122324250886182) (lf 47832447000599)) (node (lf 101717107957911) (lf 94566456573996) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708437688) (lf 1130514570432561222) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397517) (lf 136348771008632) (lf 111056580640842) (lf 88521223397517)) (node (lf 4362592315) (lf 1116991671688314932) (lf 4362592315) (lf 4362592315)) (node (lf 14832853197) (lf 1080987064327864416) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 7010591485112017682440) (lf 3227941) (lf 3227941))) (node (node (lf 125906229502117) (lf 9150539907251877609496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 102261695447098) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 134699570495500) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 765688908372852748) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1207006484530044932) (lf 819740903416971292) (lf 909809593470238742) (lf 1207006484530044932)) (node (lf 62126769446957) (lf 810742499382820908) (lf 62126769446957) (lf 62126769446957)) (node (lf 990904631520952460) (lf 1080989262411497536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 1103512761730449446) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 9329164352) (lf 7305766430581369323562) (lf 18143619768329)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 8855401042256591503444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523735103) (lf 16442523728) (lf 8523735103) (lf 8523735103))) (node (node (lf 778267) (lf 6715425574329711493144) (lf 778267) (lf 778267)) (node (lf 4362592289) (lf 981884780365217846) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195735) (lf 1117024657037197418) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 891787498379329544) (lf 3309873) (lf 3309873))) (node (node (lf 8486322024707295297670) (lf 9150620972045170425880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 981886981804605498) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720617126) (lf 1130491477466808342) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 720658405899026452) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 720660604922314772) (lf 286739)) (node (lf 11879637129) (lf 1080947481909264408) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 1035930177333149754) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1130507970141470742) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 7010483408616565243930) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1117019159478976576) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1103489672254357546) (lf 2007251) (lf 2007251))) (node (node (lf 48932092846103) (lf 1117002667811340360) (lf 8781532978078582079530) (lf 48932092846103)) (node (lf 66524816023607) (lf 918833285130879028) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 8855446078252865290324) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040481) (lf 138004682096728) (lf 1040481) (lf 1040481))) (node (node (lf 2214830105) (lf 8264952076524132401176) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 1080963973643763766) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1130480481410842632) (lf 123160269373654) (lf 123160269373654)) (node (lf 3473717) (lf 909801896888844296) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3457387) (lf 828753594659684372) (lf 1335443)) (node (lf 1342130966965354539) (lf 837755296893321244) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729259970569) (lf 109959619084352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 1130511268944838682) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 98965375156276) (lf 6789149506826970382372) (lf 10805715085)) (node (lf 12148170899) (lf 1116987273641459756) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 954873080621727816) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 1130525564072607792) (lf 2007221) (lf 2007221))) (node (node (lf 87971199107208) (lf 1117010364661170262) (lf 1071957873766760504) (lf 87971199107208)) (node (lf 16711622809) (lf 900818889976905780) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 9150593984532266614870) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 74772159561736) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 9150422813661565763608) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 8486484158687564480566) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101296800) (lf 1103490769484300296) (lf 15101296800) (lf 15101296800)) (node (lf 3195205) (lf 909804095509004300) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 111056580591636) (lf 13221568645)) (node (lf 1351104630041640972) (lf 9150503880653881835548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1486237360156401730) (lf 116555346772032) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1648386740300103782) (lf 1130534359092019232) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46732801122323) (lf 100064887128118) (lf 7305676356389798494246) (lf 46732801122323)) (node (lf 1098981675319574692) (lf 9150593961442522431532) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531272257522515988) (lf 1117002666804592712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577650871) (lf 138001460625470) (lf 16577650871) (lf 16577650871))) (node (node (lf 981886983818403978) (lf 126453166194790) (lf 107758045757508) (lf 981886983818403978)) (node (lf 9224218816401005428890) (lf 8412724202890844700724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 1117012562409242714) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 6272640657369000624136) (lf 3326229) (lf 3326229))) (node (node (lf 10773348927598900822020) (lf 8043681219631762702360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 1116992771199942710) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 1130494775330652172) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 7231844329804901122060) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490069641) (lf 900803497418096664) (lf 7453250300183650320406) (lf 13490069641)) (node (lf 11879702699) (lf 85770363551772) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 1080983764853276736) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1103483074916057126) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 116557561364544) (lf 7453376409769309945894) (lf 118209782145171)) (node (lf 105015642841239) (lf 7822239241346715402292) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215052822) (lf 1026932872340865100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 990879889489084556) (lf 8855139800492854706200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 837769590544482358) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1117018059967381604) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7453340364479616499720) (lf 3309863) (lf 3309863))) (node (node (lf 161631833481250) (lf 9150548914451132366872) (lf 161631833481250) (lf 161631833481250)) (node (lf 1468229559387750471) (lf 8043699252721969889338) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407143526599) (lf 137999446966292) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 7231979437793722482700) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1071941381091704852) (lf 1106053)) (node (lf 12416491657) (lf 7822194192156302082076) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1080966173606936634) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 137998776270870) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980775231620) (lf 819749699509993516) (lf 7305658335394219212826) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 837764095804915756) (lf 16174686381) (lf 16174686381)) (node (lf 16040714439) (lf 8456585280) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 138000118448170) (lf 2023635) (lf 2023635))) (node (node (lf 31337759285257) (lf 1026932874555457612) (lf 855780692129726512) (lf 31337759285257)) (node (lf 66524279119897) (lf 1008905279020466228) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348761) (lf 9150611997831264501844) (lf 53332287348761) (lf 53332287348761)) (node (lf 991297) (lf 630578715964833800) (lf 991297) (lf 991297))) (node (node (lf 53330676293657) (lf 6863008534118911098904) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 900819989488533558) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1130491476527284232) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 74773770731528) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3244399) (lf 101160975794196) (lf 1089541)) (node (lf 6862972516324592599178) (lf 963856087936139292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 1008918473160097856) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 137999044771866) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 7231979450987862016036) (lf 11879587985)) (node (lf 12550824099) (lf 900814491930394668) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 9150566955237920948296) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1103490772705525816) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808427144) (lf 119856096428122) (lf 882809987549134910) (lf 101165808427144)) (node (lf 1414164371814629418) (lf 9150503893848021368884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048106303450790821912) (lf 9150621006130030886998) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 6789077433839769534472) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 954846689523925016) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 8412724203990356328502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181492323) (lf 134699301863432) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 76972793430028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3187075) (lf 130849266335764) (lf 1122439)) (node (lf 97318390292621) (lf 9150539909450900865052) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455107) (lf 981902372551442496) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235950) (lf 1130507971080994852) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801155093) (lf 102263910039610) (lf 6789194543922755797030) (lf 46732801155093)) (node (lf 34638441930775) (lf 1026915281496997932) (lf 34638441930775) (lf 34638441930775)) (node (lf 134155184283858) (lf 8486457149184428113996) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121032793) (lf 1103490773510832196) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143888236557) (lf 126453166358630) (lf 8781560015069509140550) (lf 18143888236557)) (node (lf 12685107357) (lf 1026919678201331764) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 8486529217773582450784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 7453232278088559411208) (lf 3408153) (lf 3408153))) (node (node (lf 125906229436579) (lf 8855355973274968883224) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1116992771602710582) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260036) (lf 1130507969470382092) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539277) (lf 7305649320498383061004) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1269899) (lf 1008889888475185176) (lf 828744801788035094) (lf 1269899)) (node (lf 11745452199) (lf 810742495222071340) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 1035951066443415616) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990128) (lf 1130512369261789222) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386017198214) (lf 123154362794048) (lf 999890383050309670) (lf 963870386017198214)) (node (lf 135802505322647) (lf 8486322028001467220020) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 1035940072937799756) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261))) (node (node (lf 990895282853224588) (lf 6715389545532692463640) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819316910) (lf 8043618185729653817398) (lf 12819316910) (lf 12819316910)) (node (lf 53332690034775) (lf 1117018060370149476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 8781505937789120135176) (lf 3244331) (lf 3244331))) (node (node (lf 12282290339) (lf 981868290106933272) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 8412670162993851039802) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 138001460477972) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 882782498684698636) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 87966299193364) (lf 1597573)) (node (lf 96768164659336) (lf 7527082315773431414812) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745223) (lf 963880277192015936) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 1130534358420930582) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695889) (lf 963864887586111532) (lf 828746999737548826) (lf 1695889)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 7822338331533634011208) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 138000118644778) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233353) (lf 112159515197516) (lf 8191210153817619808312) (lf 48930482233353)) (node (lf 101717107974297) (lf 1080962874132135988) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1117009263874359380) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 7453115184498247565320) (lf 3162371) (lf 3162371))) (node (node (lf 123705863905425) (lf 7896026202248525037592) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 1103475376321282056) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 738667307118788620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 891820483057057812) (lf 4630585349)) (node (lf 837765199679471754) (lf 1035913683047809052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 110514207752328) (lf 1080976068271767616) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 8191237164420267802660) (lf 1812111379)) (node (lf 1387139475112869924) (lf 8412670155297269645356) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 8486529204579442917448) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 134702523154488) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107389979) (lf 1035951068926492768) (lf 909831584239665214) (lf 6107389979)) (node (lf 105016045559963) (lf 8412670159695316156468) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1080981566769725526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 675614716802023432) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 1026904284635594776) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8855464076158700388406) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 134699302060040) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 6493929530858903093260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 720658409657204758) (lf 1122313)) (node (lf 103915460010125) (lf 981870489130188828) (lf 103915460010125) (lf 103915460010125)) (node (lf 927853687049044106) (lf 117654858416192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 134701180977188) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980840614172431630340) (lf 1008908580441292858) (lf 7453313359374526644262) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 1035922480751755308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 963882478899740748) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 134703328591940) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1279039888305635340) (lf 1117024658312331376) (lf 108858631192646) (lf 1279039888305635340)) (node (lf 851282596235411612) (lf 8855473082258443518004) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 9224371956382669815962) (lf 1035951068054077536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 7305676339897124077576) (lf 3490077) (lf 3490077))) (node (node (lf 12148056197) (lf 8265096191712208519192) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 963872580610555962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 134699570298892) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293521) (lf 7010528436916257636364) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42334217805837) (lf 810733703893778460) (lf 882787995705966614) (lf 42334217805837)) (node (lf 16040452263) (lf 8264952087519248678956) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 123153758814272) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 131950724382784) (lf 828755795830571050) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 819754096684089396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 1117004866230616140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1810621) (lf 1130534361910591562) (lf 1810621) (lf 1810621))) (node (node (lf 778273) (lf 8043555118842196099096) (lf 778273) (lf 778273)) (node (lf 35738356228129) (lf 918834384642506806) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451415) (lf 9150666050922397696102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 882780299661443080) (lf 3178801) (lf 3178801))) (node (node (lf 15503646887) (lf 1008889887871205400) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 981886980462428218) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846502) (lf 16845176852) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 909804097522712588) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 891802890870751252) (lf 1597575)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1035937872303685696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098570) (lf 1130496975293464602) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 94567328989228) (lf 8781505947684724785178) (lf 1695879)) (node (lf 3959840787) (lf 1026915279751872556) (lf 3959840787) (lf 3959840787)) (node (lf 1513271053890756680) (lf 9150503904843137646664) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9224480056518695862450) (lf 1130512369932877872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349911) (lf 1117009265149542484) (lf 101162049732664) (lf 101715631349911)) (node (lf 136901614297241) (lf 7822320306140008218676) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1117009264277127252) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 720650709317615624) (lf 3252619) (lf 3252619))) (node (node (lf 123156108116112) (lf 819738703521300504) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235375299) (lf 954863185017077814) (lf 15235375299) (lf 15235375299)) (node (lf 15101313244) (lf 1130504670667014152) (lf 15101313244) (lf 15101313244)) (node (lf 3350935) (lf 828739301008375820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 107759119400980) (lf 4630683653)) (node (lf 24741897609229) (lf 85770363207708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 981901273039798336) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541573222) (lf 1130514567882424352) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013756563) (lf 100064886784054) (lf 909817290588504100) (lf 12013756563)) (node (lf 103915996995749) (lf 963864886713696300) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1035937872572366920) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 1130511271360757822) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073885339) (lf 123154363039840) (lf 8781650082664010203198) (lf 120409073885339)) (node (lf 102816351084699) (lf 9150548929844295155764) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1035947768177016922) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 6789122469836043321352) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1116976278525181976) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8855473083357955145782) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264581) (lf 137998104690700) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145140366901257) (lf 819738704125280280) (lf 747680007421476886) (lf 145140366901257)) (node (lf 8707655931444491223180) (lf 1026906485403975708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1008926169741606976) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 137999715991588) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256777044238889312274) (lf 1116994971498381370) (lf 828753597881057318) (lf 10256777044238889312274)) (node (lf 105015777091751) (lf 1080958477025542188) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1008918473831350348) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 134703462613062) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914654638235) (lf 6346382606463792283672) (lf 8781650089261079969866) (lf 103914654638235)) (node (lf 69823350956091) (lf 98964503085108) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 1117015861346893920) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 828737104132898824) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 954846692342661144) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1080966172667019322) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 137998105378828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 765688909446594572) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112710479126669) (lf 837755301926486044) (lf 82469278318614) (lf 112710479126669)) (node (lf 167130062790700) (lf 6863008545114027376684) (lf 167130062790700) (lf 167130062790700)) (node (lf 1062962225558880396) (lf 1117018059967332416) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 1130534359494672422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 31338296188951) (lf 918844284475113544) (lf 7453340383171314171946) (lf 31338296188951)) (node (lf 35737953558581) (lf 837768493851426868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 9150548947436481200212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523604031) (lf 16845176912) (lf 8523604031) (lf 8523604031))) (node (node (lf 516119) (lf 6862999526919656341528) (lf 516119) (lf 516119)) (node (lf 35737953509409) (lf 1008906378532094006) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025195727) (lf 131949851967594) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326257) (lf 891787498916200456) (lf 3326257) (lf 3326257))) (node (node (lf 11879637157) (lf 1035911485635477528) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 1026922976736215098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 828744798566531092) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548883) (lf 3424613) (lf 855768595756695572) (lf 548883)) (node (lf 12416508041) (lf 1116976278928293912) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 1080966172667363386) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 1130512368188047382) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7526974222789667537028) (lf 1035913685531148316) (lf 7231844337501482516506) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 819749698637578284) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972619) (lf 126452293746752) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 7453376411968333201450) (lf 18143619751945)) (node (lf 66524279136281) (lf 954862082686713908) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603545) (lf 9150593983432754987092) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040449) (lf 1130534363252768862) (lf 1040449) (lf 1040449))) (node (node (lf 35736342732825) (lf 8855247886883911794712) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 1116992771199598646) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 1103464381204840456) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 74772696924168) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3506539) (lf 91264834125844) (lf 1597587)) (node (lf 1342130966965346338) (lf 900805692213428252) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 57730333810761) (lf 954875276826345536) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177933) (lf 1130512368456482842) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 7010528450110397169700) (lf 11879456909)) (node (lf 12550856883) (lf 94566456229932) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 8265105225299742343240) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 138000521297968) (lf 8523817079) (lf 8523817079))) (node (node (lf 101165808427158) (lf 117657073336406) (lf 7305793463174249873470) (lf 101165808427158)) (node (lf 1116994424628740248) (lf 7822338320538517733428) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526426767385) (lf 1008923972731666518) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 74772696432648) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 837753102030815256) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 8855419040162426601526) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1130512367248523272) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 76971182817292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 111057654333460) (lf 11074117765)) (node (lf 1351106279510409228) (lf 918820094346887196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1486246156249423938) (lf 1080980466318344256) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 132507192058063) (lf 1130496975964553252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 1080963975456096310) (lf 7453250308979743342630) (lf 29139004497941)) (node (lf 1098981675520925860) (lf 1008900882987483180) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531270608053633044) (lf 9150666034429723279432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1130525565012131902) (lf 2039929) (lf 2039929))) (node (node (lf 981886983751221386) (lf 1080990363735162982) (lf 107759119499332) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 8486511179185817124916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 119855224012890) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6789149491433807593480) (lf 3162391) (lf 3162391))) (node (node (lf 11611185315) (lf 8265042148516679974936) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 100064014712886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727093284) (lf 1130496974353940492) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440973) (lf 720652913172807692) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13490135177) (lf 954846692946640920) (lf 6789194535126662774806) (lf 13490135177)) (node (lf 11879702695) (lf 1080949680932519964) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 1117012562409111616) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107185) (lf 1130504672680280102) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819738705199775878) (lf 117656804573248) (lf 8191246172719034187814) (lf 819738705199775878)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 9150611993433217990732) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056413) (lf 134703462809670) (lf 2056413) (lf 2056413))) (node (node (lf 990895282853224602) (lf 9150287705672744402968) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105015911309487) (lf 7527109351664846848054) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 125352782151780) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 855758701360300040) (lf 3326247) (lf 3326247))) (node (node (lf 161635054706722) (lf 963853891597418520) (lf 161635054706722) (lf 161635054706722)) (node (lf 1468229559387742274) (lf 8486421110491804434490) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407143526567) (lf 138000118136852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 855760900920426508) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 828750296124751892) (lf 1138821)) (node (lf 12416589961) (lf 774704906270769180) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 1116994970625966138) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 137998776336406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 837764098019508268) (lf 8191102050933888303130) (lf 1187979)) (node (lf 132503030833297) (lf 837764097147093036) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 1117024657037197376) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 138000118513706) (lf 2023603) (lf 2023603))) (node (node (lf 48929945329673) (lf 1035940073810214988) (lf 855780693203468336) (lf 48929945329673)) (node (lf 66524816023577) (lf 1026919677798383668) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882121) (lf 1026937271729553492) (lf 66526426882121) (lf 66526426882121)) (node (lf 925793) (lf 6789032397843495747592) (lf 925793) (lf 925793))) (node (node (lf 88521223381137) (lf 819738699360550936) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 8265060179407863906358) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1103472077786349576) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 675616911396077580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3285391) (lf 101162049536020) (lf 872488965)) (node (lf 783720904639398026) (lf 981870486714056732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99135754527523827993837576) (lf 1026932871938015296) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906480301) (lf 1130525562596212762) (lf 15906480301) (lf 15906480301))) (node (node (lf 792721505079361672) (lf 1026919680147488820) (lf 855774096133701668) (lf 792721505079361672)) (node (lf 12550824083) (lf 8265060173910305767468) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 8855446071655795523656) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130514569493037112) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1080983766665396314) (lf 891817185193279550) (lf 1269787)) (node (lf 1414164371814629402) (lf 918833288486420532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103972048137830297584074776) (lf 1035945570495938646) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260681) (lf 7010438362724686807048) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 963853888912883736) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904068) (lf 9150593966940080570422) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 137997836746760) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1071933684510261260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3219847) (lf 5903651740395191353366) (lf 1237127)) (node (lf 95119232770189) (lf 954848891365916700) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 1008923970718318656) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 1103489671851704356) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 918836587893719098) (lf 7010591501604692099110) (lf 46732801187861)) (node (lf 31339772698647) (lf 1035922479409578028) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154714497220) (lf 9150539935839179931724) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121032761) (lf 1130514570298343492) (lf 8121032761) (lf 8121032761))) (node (node (lf 15944730714125) (lf 131950724382826) (lf 108857557385286) (lf 15944730714125)) (node (lf 12685058221) (lf 8855464075059188760628) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1026943867457142880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 12148121765) (lf 9150503878454858579992) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 900822184887844922) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260004) (lf 1103489670241091596) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178833) (lf 738667310608580620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 1116976279800709144) (lf 855766398478565398) (lf 1400971)) (node (lf 12819226795) (lf 7822230229749414133804) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 123152416636992) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186096) (lf 1130514568285077542) (lf 16175186096) (lf 16175186096))) (node (node (lf 963870385950048390) (lf 125353654517824) (lf 8781650069469870669862) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 819754095341912116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1117004865827848268) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007229) (lf 138002265931850) (lf 2007229) (lf 2007229))) (node (node (lf 270363) (lf 774702703086764056) (lf 270363) (lf 270363)) (node (lf 12819284142) (lf 837769593363054646) (lf 12819284142) (lf 12819284142)) (node (lf 69825498701915) (lf 1080990361923174502) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 7305793433487435923464) (lf 3375405) (lf 3375405))) (node (node (lf 15503515811) (lf 8412724187497681911832) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 9150539925943575281722) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 138002265882644) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 8781532961585907662860) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 87966836064276) (lf 1138823)) (node (lf 101166211170440) (lf 8855247889082935050268) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964745) (lf 981894675969933376) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 1130491477735243802) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1433739) (lf 981879286095626284) (lf 7305766421785276301338) (lf 1433739)) (node (lf 3691421747) (lf 963864884029161516) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 8265060189303468556360) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 1130534359763107882) (lf 1859795) (lf 1859795))) (node (node (lf 48932092846089) (lf 963886877550231636) (lf 891813888269008952) (lf 48932092846089)) (node (lf 136901614297269) (lf 1116991671687970868) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 116556689129556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 630578719991365640) (lf 3187075) (lf 3187075))) (node (node (lf 88521156264080) (lf 8412535036313332006936) (lf 88521156264080) (lf 88521156264080)) (node (lf 14161600707) (lf 918834387998048310) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1130496974085505032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 747674506507747340) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 909834881834975252) (lf 1409392645)) (node (lf 1417261) (lf 85769021030428) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 1117004865827602496) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574827) (lf 1130496975696117792) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 1116991672963498036) (lf 882795693897973796) (lf 10403111059)) (node (lf 1387139475112869908) (lf 9150539918246993887276) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 8855464086054305038408) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1130525564609478712) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404369013426366930962) (lf 1080987065200279648) (lf 104459510874174) (lf 10404369013426366930962)) (node (lf 103916399648923) (lf 8855392017465150701620) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558297154224275530) (lf 1117010363788755030) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 8191029983444245594120) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 1035911484024553496) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 9150611981338590085174) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7231799293808627335180) (lf 3342663) (lf 3342663)))) (node (node (node (lf 145137145552900) (lf 774702708119928856) (lf 6272631657866327261206) (lf 145137145552900)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300426) (lf 1080981565829988416) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974385) (lf 1103503965503078436) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 828753596270444582) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1080958476085968940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 9150566957436944203852) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122612) (lf 138001863475268) (lf 16712122612) (lf 16712122612))) (node (node (lf 1279038238836817932) (lf 131950724497520) (lf 999907975907491910) (lf 1279038238836817932)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 123153758896224) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 6789194527430081380360) (lf 3522845) (lf 3522845))) (node (node (lf 15369412773) (lf 8412670144302153367576) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 981886979388473402) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 137998105182220) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 7305676342096147333132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1206988891270258692) (lf 810733704162213916) (lf 882787996242837526) (lf 1206988891270258692)) (node (lf 16040583343) (lf 810742498040643628) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 1035953265466703936) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 134701315325990) (lf 811091) (lf 811091))) (node (node (lf 31337759301653) (lf 136348502523968) (lf 828755796904312874) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 837768491032854580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 8265105231896812109908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1126034063100707004) (lf 16442392656) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 221207) (lf 9150359763266782461976) (lf 221207) (lf 221207)) (node (lf 35738356162593) (lf 954863182198341686) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523604059) (lf 1080990362862747750) (lf 8523604059) (lf 8523604059)) (node (lf 3211569) (lf 882780300735184904) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298467) (lf 1026904286380720152) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 8855419042361449857082) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 138004682096660) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 76972793987084) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 90165322481684) (lf 1204363)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 109958276907072) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 1130500273828397082) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 7453376403172240179226) (lf 1695919)) (node (lf 12282405043) (lf 1035922479140831276) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 7896161336625625464904) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2040053) (lf 1130514568956166192) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462601) (lf 116557561708628) (lf 999900278654959672) (lf 101715094462601)) (node (lf 12416622745) (lf 8265042163909842763828) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 8855419057754612645974) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 828737101985120264) (lf 3285391) (lf 3285391))) (node (node (lf 123156108083344) (lf 837753097870065688) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 1103486371437723656) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375425) (lf 855760899175251980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 108857020432404) (lf 4630814725)) (node (lf 26941055082509) (lf 9150485866255372320796) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1008922871206674496) (lf 50032947060803) (lf 50032947060803)) (node (lf 1648379043718709350) (lf 134700912541728) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 90165859713060) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 8855419034664868462636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 8855473093253559795784) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 1130512370872401982) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 125353654567012) (lf 891820483728162884) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 8486484157588052852788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 8855473103149164445786) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 720650713075810312) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 83571339952152) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 9150620988537844842550) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 1130485979237498892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 7010456379322219577356) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10268778629) (lf 819738704393715736) (lf 8781397859094644441110) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 8855473069064303984668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1026940568519524416) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 1130534359360454692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834835) (lf 102263910547514) (lf 8781478932684030279718) (lf 100615582834835)) (node (lf 105015777091735) (lf 1116987274044571692) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 9150593979034708475980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712106168) (lf 138001997496390) (lf 16712106168) (lf 16712106168))) (node (node (lf 103914654638221) (lf 6641530511643681980440) (lf 1071967769371410506) (lf 103914654638221)) (node (lf 69823350956087) (lf 9150666023434607001652) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 8855473108646722584676) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 828737105206640648) (lf 3211559) (lf 3211559))) (node (node (lf 125906229436549) (lf 8265105198911463276568) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468220762355195970) (lf 1116994970222854202) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 61029808136231) (lf 1130534357749841932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7010555458514021908492) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112711552868493) (lf 85771235622940) (lf 999881586957221910) (lf 112711552868493)) (node (lf 1369155863667154988) (lf 819749694476828716) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062970472097464460) (lf 125352782102592) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 1130500274902138922) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233367) (lf 954873081225707592) (lf 855777393594843178) (lf 48930482233367)) (node (lf 31339772813337) (lf 9150422829054728552500) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 963886876946251860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 138004682096720) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 778263) (lf 810731500105793560) (lf 778263) (lf 778263)) (node (lf 4362543137) (lf 1026920777310011446) (lf 4362543137) (lf 4362543137)) (node (lf 123710025162959) (lf 136347898544234) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 8191246156226359771144) (lf 3375413) (lf 3375413))) (node (node (lf 12416508069) (lf 1116976278525526040) (lf 12416508069) (lf 12416508069)) (node (lf 8486466154191170060422) (lf 9150611983537613340730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1130496975025029142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 855766396733407252) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35bc69f8c03043e0a043ba87170eba483409a8e1aa42f1b847398edf241a1d9439187b507c20f941c584d51dde4856243858aa427013c3718e8d1ce63b7c137837101420b2424381e91dde1d941c587230f6a0f82908c1a1046948360d381e6a4030e2c1f04e39843e300a6f4c6e30d2a1a2417a836a9b930e2c26e83e68e3f1c7c7858e63026e391473f9203013e38e40d38de91b9147fe3708e9c9bd33a8c70f87650e461ed40bd8ea51bd23a828f3c02504693c1e37181e523d6068473f826f046938e603591e71e0e397c71c471f8dc61c7c1b551e782de05c470f91e71c013a76277858a9b93079c2ed8ea68f831a4434485f48e3f3c2c09b8ea11cc61d3c8fc8e7f034e0b240f287630e3e1d246e487c11d46387c0bd8e9d1d493a8e03691e69d3b1d9439187b50ebe1c6c3de8de9090e122c74f8e9d0c3611841c584469bd31b842c584d509de3a8c74e840f0bbe0f923e0c2c91c023c1c0bf91e31d4a02c43e08de909aa037407c8ea29dfb197c32d8efc95a32b4456b863b15b947d64278776a3d33244644863b19051dee391877aa34705dc0bd8e10a2fb000c1f04f0b84e6480a783ce1f02ee3802782ce1d02ee37fa76cc6e3036208d24bac26f06d904de9068975026e1ba437282791d2f096c722c26f240537de8f582c906d5377e8ff875c92eb48141648975026e377c6dc824f1d2e1b8c1b682731cfa37dc8f580310eba1c5c3948e4500ae3aec07a82df1c29397e0ad92089c8b1ca46fb8031021a015a6efc6e306d625d409b82531d52080473e824f1d2e069c11b82c903ca1d7438b8f0b0eea0a043328efe938b1b8c8fa49a1909a1d724bac137241e1d3e37486e50dc6097c131806f04de06ac11a4137a3f23a5c4ba8e45241e3aa411d8ddf014a47e474b8e45241e3aa44ba823b1bbe01ac11c8e5f008e480475d80851bee056c71a874f029204da3a7c1111e0904de09b81771c2904de4ba91f91d2e39149078ea90476377c03582391cbe011c042808908ba04dc3a78ef50a6a3c1c77f87c109aa3c144d084ef1dd926861c5840f07be1eb438b87cf0936199478547c18dc61b848fa858a8e9f117437091ad08e23bb476c8eff070e101c0bd8f07090e161c2c5858d09aa45f2224c84d0f5904de754823b1bbe1b8409b8ef5235a11c47768ed91dfe101c224817b1e0d112637091ad090e161c0c88433138904de754823b1bbe37dc05a845d00d61b94370866d23d23c1c22487c10e3e1d3c09b821f1a8609ec63144498dc61b842248445043e0e2c4d08eed0322468a907c6e323df09a41b64e45a3de3912906d20304d23aa2905d2050dc61a5434482f504e60db2904c6e30dc2481e0368144a40b1b8c1b55201a402480e371836ca4031b8c1b58093012e47e474b897504d23aa411c8e5f0476377c023808505be38548f78e4502b605dc71a47478e8e47fe4268728a3fb213c3a051fb90a620da8fcc6e323e701bc8f9519580e246528fbc7230ec947d604f836c9043214441051e78dc61b848f351f384de08c24bac6e312ea0db28f8c6e305be0daa8f7c6e30dc205bc0b88e351c2a47b603691e6a3d7069c0f249758dc61b8404b809f04e609a413791e91cfa3aa474b8f07034e162c26a836b059207943ae875f0ec61c5c38d871f0eea1dac3a4827d044225d471a8147016202dc70a8df701ba03e478249758dc21a243408177026a385416f80e31d761b6c4ba830f158147a637186e102fe05ec70a8e3523cf02dc0a351e581260db28f1c6e30dc247860368146a3bf122c2c551d189161672424c6e304ee0db2265c6a30776159426541b5a3a21e4a0d9c1b3036a1a72392c7251091477607182f4a3b704cc0a9478190a21e028ebc6a523ad476635a83dd09bd475e14f82c0a3ab1a7c25484cc86470d34191478b90a61e2a191c69f05420c8c16051d38d4612a42b384cca3a3214c3bf51cf8d460a8416051cd894a13128e5c0db05ad20ee41d867ca3931d4c3eec8450fb91fce34f86d88e4f1c9c3f98536a38f1fec400879aa38b1f648e1c8530fe5470634f86d68fcb214c3f24783908a1e0a8dfc025004e16e20b4c56900fa064c0b451bd837209c411751bb8d72143406d84e0a37309b411751b78a0646d625184c2a367004401383d0a3630d048d2806f035609bc11740c189de139c06051af8abe066227ec39509f946b60388485072a116a8d5d1ab1f0e10447be51aba3423e2420a8f7aa3530a048d3c75d109a1dd21a2c6e306960d128d2c6e30689468e24584ef0b054686213840f1f01467e4178748a33b0d2415082bea337026404e802aa33306b40d7869ca32f014c24283faa32b121c22d519380a61b5c35d86bd08054646054811b032d463e334867104d6463624780a0a317158423f51898d161a5c27c46dd8d761b728c3c0a9023606623fec84d0ff946162b08482a3072a9c1a58be08dbf1a7c36f51818dc6302a8bfc0ad052545f61ef849922f71eb442687ce89fb01c4242845289ef13f434684f69b6736ac29a8db283bf1a940eb85d4839b077c0e6802aa2f318bc349868522ef15a41a986f6a2eb15a437b5173836208b28b8c843100b2144402516f8ac21bda8b6c4410a7545ae05f8142a2d312b4257802aa2cf0a6c1ac832ca27b44f489885df21c145960d8826d03f5125e2b684a70a6d124e249849719bd) (ReplayFast.packedGroup 6 0xbec37186e106ae46b474789f9159e073c77e8d3f18062d5414c81351adf0ad40da832e95a3214c3c949f98dc246b47478e4513f2196c602821f1d2927e690f89f9138a365c6ff80f51bcd1d3e38d87170e3e3c2c09b86e90dca1a44344866b0bea1d3c72e8e450cb6176c12d8e47138a2b3a3a7c6910d021b942e78215243e1ba43a78d6f1c8a096c568865b0c6a3a5411c8ace95a301c45688239047e3a246e38e950bbe028c0208d5f011216fc2388e869adf1ba4372824f1ade3a5c567474f809a1b848d68ef31ade196c2ed8ad11abe1d3c2df80a300823b3c21880689adf08dc11c91f91d151c6e785871f0e2e1a2409b86e10d22384c8d685fd0e361b943358ddc8e373c2c34486910dc204dc38f87170dc60dac16482271bee384c8d685fd034e47ac3af871b0ed6088c372866b23d2485c13d8ee90bbe35ba709c6e50d221a24737866b0bea485c7794df78dc637dc4ba8e8a9bef1b840389203013e09bc22d802723c63c126eec6e11cde39e48d6865b1cda17646b7471d99161c046464717826e1c5c30d8e130e3a1c7c785817102ee37dc11d8e430dca1a44344866b0bea47a413d8d6f0bb6377472f8e32a3d332048f48639191937de0d38df6a43f1b8c18c836a9c871b9434886890cd617d490b8e428e2f384c90f91f90e2e05c471b52258bb6482e0d181e68e2f04dc38f82270e3a482c709921f0e2e47e478586e50dc61a44344836b06323c1472f8dc71bce08fc723820d0cd617d474a8d970cb6176c07a89f88e2f47e40b88f051c6e47e46f3920902921b8c72f836b1b8e0b2401b80770e6a1cdc38b871b0eba1ddc0f482810c6a18e456d521f9c26089c3a78e4502e23c1472f8e36a43b05c40bb8e169c271c7409b82270e3e3c2c7098e451bfd384e30d8e12a4371dac8fa82809c271b9434886890cd617d470992178cb6176c6b7520b844e482a8fdcbc7178618e45dd4e918062015a38ec1371e161c7c7228e610c361b9434886890cd617d473c865b1afa1c1c8f442279e161b8c38e8226849f39bc2ef8eda844f093c78582271d2247ec73751ff909e1cda8fdcf0b026e1b848d691fa9d2304dc12782270dc2176c74891ad1de53a4609b8e8f8bbe176c7744e758dc2386c71485df235a389a113cea3049e3c2c09b82271c36176c7194227826e3a3c1278f0b044e186c3708e911cea2b548fdce6d0cbb176473c4227826e3a3c30d824f0e3e1b940d391fb044e1c5c3ba865d05061c1c3358d7c844f1da409a8226a3f71b943708d470c7219ac6a14ef99dbe2b5477c4df78dc6088c3b5871b0ebe37da8f8c67d23f6200a748c5350df2351a747cea3049e04dc7858e611c3a177c7488e888c8b011c042424f9d463c2c12786451d1e3874748cad502f63a42747c6e30e3b01bc1378231046a0dc40e3921e8c8b093c56a8ea3026e1c7c78586451d1e186c8f88e1b0e3a39d28f8c1a7241a3bc6111875f1c73213c3b5471d826e3c2c1278e8f0c361b8434886890a6a17d469e464595aa1b848d68ea31de2197c32d827b1c72186c77c86450e3a1d849068e788c8b1b8441686450aee318a778cad51d463a3c30d863f105a1c743b08ef1241a39d2778c6e50cd61b846a1920d0a6a386a747cad50dc246b47518e399c5205ec7784ad5891647fa127cea3026e1c7c78586e50d221a242fe8e8f049e2b5433589c495ab1b8432f8c05043e34f409a8e2a938b1b8c71c8d6e849f3a3c78586890d2217f475181370e3e1b941278e1b241a1d7438b87750cda38ac32f921a849f1b947478ad5049e3c2c34486910bfa04dc38f866d23e2485c77e89c494bf18dc6a049c580d61b8452f8083138a115a90bc6e30dc2487477751f18c3619746b74dd79cde46a49064ad59e161a2434885fd026e1b943368ace849f1b8c8f2874f1d1e093c78586890d2217f4751871f026e1b943369217159e08ec6e98dc11bae197c2098a5f23e23612567cacf15aa18dc5684e8f8dc625d47475223847e0a02900c06b00820212602c6e3180a18dc6004a5f8dc61b8469f8c030266297a8f8c04f0dd21b9c8f880690236059a8f8c6e90dce01040b54e8f826e3a241278f0b0d121a442fe871f0dca19b4746865f197e103c747424f9e161a2434885fd026e1c7c3728405049e1d3c8fc92011b8e398474492131b2e019c3368e8d0cbe27e490191f12449484e017917d00b6079c39480090e2e1eb41f052019d4610147858137242e1c7a127c4051e163a8c38f81372426485c1274723a44648343b2917d0e4636ac3da9200a4471b8c3708e1b1cde186c60081351a7945f63ae87650e2e1c8c39487b522f9093e785824f0d121a442fe8ea3026e1c7c372866d2445093e03586e304de08c41b8824f05be0842911c6e30dc23874746921d8cbe34fc09a8c02a2fb45f402d521380d63c2c34486910bfa3a8c09b871f0dca028c033921d0cda484c9115227907e1ec2912c26f0d121a0436c8d751d020c3c8f4522380d61b8c34486810dae35d48f88213244209bc1278230a4433a5474786d31d01484e202804f0dc61a4c344865f1d1a09bc909823509ea0094074521f85be084a90ec405242d48663b287ff0f69485e34486910bfa1b943369217243248343ae87170eea486c32f8e2b02f63be290dc6e31ade300c10f8280a433386c0bd8e74a42f1b8c37092170cbe)) (q (ReplayFast.packedGroup 6 0x301a36dc6e30e41089670e81a71de247aa061ce43050a03440618e2301961b8c76c822503ea1b6c390cb5b15191b6e70f8e230dd21a0434486e504b607fc0e98e210db238cc1b98c7916a63202112ce1f1c461ba437286e3044a096c0ff8e2106e610fe5d98bda844b1b8c5e18a8c81971ba4372806f00d6097c44e40c39c360a1470f8e431c46034437486e10dca1b8c36d8e1717fa46045fa8a8d11b22f6c1af837316de1e4c71087650ec20c4c18c87ff107e2bf44d187210eda089470e8235005206840d58263014a065c0418de308b22fa406580c31c5210fc0054bfd9c86386c1428e1f1c4603445d982c906b62ff23c9c6e30f252ff637188f304fa1de441f87610f2747ac0f292111c391b6e72181731c450b460ff825a850b034472182d10d021a5434886890dca1b6c7118bfd051a2ecc142835d1afa1e4c17881fd03ea38cc2e78d730bfe359a3c9c6810d221b94104831b1c66173c6bf860b1acd0a1616886db1c462ff45d98285051a1a543448c0903ea0bc43c98e32981319348f48e3497fb1b6c71182d116b72b6c1ae8aa08db70b4434a86891d461b6c10182f917662d6a5e1cadb06c62a0a5d9cecf178e0d745c14b5b8db63b243c9870715b60a34577c7111af91e4e348868104121b942e782030d122a8463c828d050a32242ff874119011b6e75186950d120bcc16886db051a2b6c5418aa106ba1e4c70246db8d2a1a2417982d10d021a4437286db1706322464683631c0a3aac1678e6903fa1b642e78ec91916182c63c46db8d2a1a2417982d10db60d741ac8bc68db71a5434482f30d0238143c98a830db6074c36c8ec917662f143058bc28db73aac37486810d2a1a2415f8aef06161b6c5e247939d561ba434086950d120b3c17e83051cd207f415f8b5a85a31ba434086950d121b8c8c08a8d051a0a146038bdb24060b44751879305e62dbc1af8e051d560b3c17e8e6915fa07f415f47938dc6301c8c086810d2a1a4434486e50406082417c85cf16de2ff41af8ec90bfe30043a0c5f50bf2123432842d1a3021a0434886e50dc6388c1af8b6f05a2082418d8e330b9e30243058bfc85a3388c3a08e2081a30344168475d86be2dba3a0d1810dd21a0434a86890dc60d7c5b782f103fa0afc36c8afd06163022168d1810dc61c1c5ed40d19c86034214ec29905690346068875d1c463a8c745829d1d360b441048e4d0e0e3c12168c75d01a2388c7518e8b0e0e3a5a14ec0d10eba388c7518e05046e3974741829d0f26214c3bf8239047637346f680b31cda0a6415a82fb1d2e0df472f8e3a81a31d7414e8797108a1e3c3c988530efe08dc164829b1d2a3a8c9028e051cba3a0c3a08e691d1e3aac16880d09d1f07fc1018e4d04723a6a3a0c2c9240a08dc72e8e831d4638141678741047a37347518e051cbe3a1a72ec06d0dc63a3a3a0ceab1c9a0ad41068da11c8a3a8c7028ded016603d472e8e9081a33a8c16492051c0a1a043448e6905aa0bec7748e4d0402368436c8e450202015c395884f1bda1d0405980d105fa0c046454ee98d2a1ba434082fb037a0afc16492050d1237b41598b13060a2d6e36c8b5a9d2b0b243ae86e31c4638f41b8475d9d9e1d72747c233169b00948f1475d8eba0d5c34a86891dd20d747478b4d1d463a52774c75d06ae3a2c7518b4c9d1f2e0c18d871c853b1a54344829d06ae1d74199829b05322d347518e8b06ba3a3c77481ff05f22e0a774cea30dd21a0434a868905e60b045774e8f8dd21a0434a8b1317060c4c15f4b4d846e1b943718e1d00de08c413282711c3e38d4715866d0cbe0d946be475d86ae3a3c7678ee906ba2d3477e81ff0412386c7198e1f23d61d744268775050619947154efd9c421a0434486d91c66322c3698e2c96a718046454b4d8dd21a0434a86910d121b9470c8f05057e2e0c17881f50db238cc2e78efd169a2d4c3008b5a9e0b1a0434886e50b9e2e0c1898b131dfb06fc63c4ee98d021a443728bc71dfa386478283131dd13c1637486810d2a1a4437282bf1dd13bf61ab86950d123bf41788e2103fa387c1b98c8c9dfb1b941048e1f191a09ec3388d7c9dd32d740df85cf1acd3a3e7478ecf86c60d646464e8f9d460d5c745835d1d1d3a5e75186950d123a52747cea30d2a1a247478e9585e62e0a747cea31d162e0c18d870119153a2e34a8689178e0bcc18d8c8d06631c346bf429d865e0cc414e82991cdb39b472182371c46368473c8dcd1d463814051920102b63a1e0b88e3a9cf308f411d8e4d04163a6a736ce431c463a8c7028ded01ea391402b8e5d8e56213c3a080d180da1b843718ded01a205240a24e45806237b2721d2031c7b09dc13482269c6f1d04427872a9c27387430d8e289b6736cc6c54df78dca123c6f4c6710ca1379634886891bbb17e432a4dd7814648026e1cdc31bae36f40a58dc09baf05440a68de29b87379470b814f1b8535be0278d6e9b8f38f40b88e089adf0b7c0734b558152065a567c2991add27e690e8df902de37ea4e2ce3702de05c470e8ea31bfd1d3e42687688e3f1c34553471b907e1d8238bc83f0e59089e78586e1044e1c5c38d8e6f1bfa01c4901809f08b6009c8f181771c351c6e1138f0b1bd21c6c38b8227026e1c7c78586e50d221a243a7866b0bea27e4779865b0bb6480c1378e8b138a375a4fcc20d037a) (ReplayFast.packedGroup 6 0x112e47e824f0cba104c0bc8ef51d96121c760838b08961efc41f872d040637b47558031021a016247ec48f1de9093e37191ef049e1eb60bc8ec4849f05e47348ef50cba1b8491b858b0b0e23f426a858d1d96480437086910d120f6c209824f0bbe17f43d68d411a7a213431b87cf093948de32e848b091e121c75f8ecb1d82177c1c58f0508961ebc3dec84f0f7948b60378265014148a60388456849f104c127521d815a0282147c28f0141112e22584451d0611845a98dcc9deb05e490e4dc59cc22d4c6e2424f87b60f7c1f2838507163b641278ef4a43b05ec76352119b9a2d4c7414e17812a067a32ed2110cba385c907865ca42305e432e88491d953bc63728de984ee37a232ec65d1de205e4900cebf15aa2f9e0bb8e0491fb1b842c586e70dca37741358053235a48ac32a806b07e6483c6e6847f1d923b04230842b11f919760bc8be7243a1972601c6e5245919765f38c0302f219741138ec49bcb0f6c6f2465d97ce0f6c32e81791bca09dc7624be798061b84778865d0b0e16342c584d502f2104c5f38beb1d963c2c74d865f093a1f4c41f87b107ca04d490f4beb84ea3bf25f3c41318061b84778865d0b0e16342c584d502f247e476581350d120f6c34885fd17d62f9a8fcc4131dfa09dc1388e831cd2069c8bd83df070a0e2c76c8ec0a2f71eb43da884d0ffe1f3c3b2849d03ce195c2eb864a980705e4601921693f304bc371816f13f238ec602c2e906e1300e60286e11de219742c3923702f2300c32e8ef10dc2162c26a85870b1a301420986e70dc60e2c1ef87ad109a1f3c24c8441026a2364914923a9dfb194432a86570e47175c3914c0582f2301490b4ed98dc2302e038845a980b05e41ed865d1bba3b2c900865d1de21b842c584d50b0e16340bc83db1bba3b2c20986890d2217f409a8be7980a1c8e1f2917b0939197604f86e302f23bc424591f9013e1b8c0bc921102f23bc42478ecb090e1b943718be70e4619b432e8f0b1d823a6c30d865f026a301a391c1791de2121c3918c03a41e3b02391c13502f23bc42478ecb17ce122c37286e30c36302c3918c010c7219a460347238d221a242f9465d82f23bc42478ecb17ce104c243848b025e015434886890bfa04d432e824f0e451976778848f0d12122c34885fd02f23b2c371861b1802177c32e4be782f22f9c39a8f0b1d052f9e778848f0dca2f9c33681791d96122c34886890bfa04d45f48beb8bbe487c7314be98dc630146014be7813e05e43718be70e6a3bf25f3c1791de2123c76584870916027c34886890bfa04d476c8be717d22d4c9078e8297d305e49078dcc97cf1b9c372807308c211fc3718be917d618ec5f34d73805e0e2c23080790e721cdc41f884f0f621f446b9523b80a2099c0504ddd8d221a246ee5239883e126291bc0710dc2116c1c7801d08ae1b9413380a1014e4612604c275181148d6348868904d6195491585f89df33be470652338916123c77652318006016a917c58d093948b613a8de89bbb09ac6ee4eff891e3bfa6b9c6e108260f7c6b98498a4571b9c370848b0b0e0284914c0ad0b49487e37286e30cbe19b4606863b180d2d4e1328b529de305ec0bc8ec71de2483c113521d9e163b1290bd20f1d8948461b68ec4a40700cc02d52018bbe483c73451f986da3afa8f4c38f014e120a774cee908b53b2e09b8ecaa30300bc03d4ef182f63bc413b81791d8d3c161c5841307c13bc60bd86e302f23bc276bc419081a3b5a77ec36d1d053bc61b68ec69dd300740504ed98dc60db47604ecf8dc601bc138823500521b84244845a9d170cac3718e8a9d2f1b8475f8ec7235a14d47604e958186384c71a444b8c36112a747c7170fa53a2e30d86fb1815351e3838d469cdb1ffc3b281e69c2f18cc1134de3880a016a41cc851107219f239dc0770e761d925e1c6e10dc62f0c1ac835f17f535f637086e316f631a41b18bd69ae713542c685849aaf00cc02b4c098bde19521bbc37705052ff62c9849c97871b843718bab06ba2db25d9c37917b52d6e1358654951b06ac54647a7907e1e9a3dbc79d0f6d2d4e03586e3049a08c2520c70114812bf61358668959f39fc1958e9a8e6b01bc39a4a8d8dc601bc12482328e831a443448740950701dc02c8a778e2e1ce24d1c32b04411fd608781031bc11f6e37486e50dc6098c130879584ca08d239ac6e30e691e4e42887948edb1c0469847698fae1e7439e473b8ffe1cea3b0c7031919191603580a704a619123aec35d159d1cd60d8826d04691c9639287e08db721443fa443f8e26355a168ce231d463812068c8510fb5032e14c82b6818703441428e4301863a8c1688e0501963a1a0a2c6e51bd1032e06582d11d463a6c37086e3028e051472f8025029237346f6803700ee1cdc39a884f109a1ddc3b4843f046a09c41408ecb0cbe3b1221fc6e90d021a5434486e51d06097c1118aa1034e06947348e4d03fe0bcc75582c115060bf453b42d19d460b4411280cb0dd21a5434486e505f20bcc0f88ed903fe096c36d42d181961ba434a86890dca1b6c1bc82f905e607c476c82d086f31b8c21f40c39c861b8c71180c306f210fe5d9875d23010de67218e2301860896371843e8187030c1428e431c46034416481f11c3608941388e1f0ec20de41b28c8c8ec338d470f86e50dc638ac33687218cbe))) (q (q (ReplayFast.packedGroup 6 0x5163b28e2302fa19740a28df88ecb05e40bb8ef51c0a051656a81448e93186c5d947418346079239bcdfd0596380a22dc2890141115e3a0864c828b123c6ee4131826238f4371836d026304c437086e3028a388c168806d028e009c22b845a8e5b123c6014457826205141688e231bda03d490481491c8a3a44395884f0e6e05c471d8ec51cbe3734221c46100f10f9e32f849a828b1b840a291ad02621974243858b1db2115c26a8385071e3a8c7128e271dae00d4567805a828b110c0a283e702621b9c37086e50e5a3a8c904817d02e619747008e151c0e38246fd848b0b0e397c0c8866d1c1a11fc6df8e0f0cbe11843fa89cc8e5b04c4713817d0cba2b546fc4443828a04c406184430e6a1eb47518bc28e47242c70a44dd9d3e39fc30d8ea888870f6c0a283e708863a8c5fd845688870f6c34486910bfa04c43728e351c3e386c2ef866d1c562fa432f83651aed051622189f907ce1374751920902920514138817d030205cc7008de11bfe37ec0188e5f1c1e36fc77c87f5047610a454144dd82621b8471384dd0b1613bc0be8df8888727e41ed84431d46115e09886e10d121a4c5f5865c888727e41f381311c52300c1c581311c3637941388e1d034e137471686e10b0e16342c584d50262105c1ef917b1c550f9e09880c30dc21b8c22183e71c460b44765806d028e009c22b861b08b73b0422d848702fe3b1a22bc3e70e46099474143e788861b9c37086e50e5a0f9c39a826717ea1eb4038845708b647a491d43e78e5a04c437086e307ce1d2403891ad08b6389c01381468e930f9c221872d0262030c37086e30eca01b4751814717ea02c413284dd0b1613545468c050c3639bc7048def034e0b4c07a80dd0e9220bc3b181eb0bb63bca602cea302fa37fa546c17d1c291d9609886e31c4e1eb4029806f04ca08c414580a087cf110c39681310dc21b8c26e858b09aa2a3421e807108b600a4013838523c638d470d8e7507ce1ed43ff87650f2a04c49068e1c951b1cb437084dd0b1613541ed84430d121a4c5468ea309f52a360988e351c3638a43d685df07162a341f38e190f6a068c7364bf58dd21b9c37086e317e91eb60988e948e5b04c4396865d013e026409880c30dc21b8c77f84871c563bbc0a3861b004a08d4746472d82621cb432e809f013a026409880c3246648ac24387ad0c363b6a396c4430e5a2fee371809f01321b840a38025046a3a8c09880c309ba121c5e1c17d1c2a3824485c61b1bfd1cb609880c31c6a1cb439a8e13090e1972396c1311c6a104c0618e1b0bbe1cb4709848709b91cb60988b532426370226ec1310cb9110e09886e90dce1b84371826b0886388c762806d2412051c00c8bc302620b446f680f51c8a1224247848d1d823b1c75f838b09b9110e13581310dd21b9c37086e313f230144fc844302621cb45fd826b12161942396c6e70dc21b94036806b00e2370423f872d1c51242e148923a888709ac09886e90dce1b84371890b1c463b140369209028e00645e1813105a237b407a8e4501861224247848d1d823b1c2218ebe921709ac09886e90dce1b8437189f9121630167158bf580da48240a3801917872f0c050490b93f204c437486e7121630146048e2700da2fd49044c0593f204c406186e70dc21b943718ddd235a2fec036806b1c5211fc22088cf06ca24525fdc9f91bba014c09892350cb9242e4fc813107b63774485865c97eb48ec5e1c0a7015a05b2221c44309bb104c26e8059159f0f7c52fc4490e511c8e09886e10dc6388c741806d0e4527e609888fd891e19723d6c1310dc21b8c7138e890e47479c0a3465d82fa06047088ea31c5d089e7348ecb0dc21a4434485fd1d7e177c69e413786320bc2098c131026e089c424813688972f0c6be41378f5a04c447e822702621b9447e866d026e19742258acf14be112c09886e511fa19b409b865d0dc227e40bc81770e463bd252fc44b02621b9447e866d026e197452f8acf8e6a05e43708ecb1d7e3a0c32f91ad17e9297e22581310dca23f433681370cba27e42458ef493f31a443448eed0bfa2fda47ec13711fa04c4778848f091a05ec77248fd826e1b8447e817902ee3bd475f87239d3a3812225c13102f23a6a09bc1310cba1b8434886890dca0f6c4fc866d08963c2c09b85fd17ee34fc73185df14be34f2225c1310dca27e4336844b082619743708bfb0e6a2b3c0bc8ef51d96162c2c3865f17ee13542c6872297f704c437289f90cda0f6c32e86910d1217f40bc8ecb1d362fde32f8d3e93f3112c09886e51bd204c42258c030dc205e477a858b0b0e13542c691f8889704c432e86e10dca112c39a89f91e1619b456781791dea3b2c74184870cbe2fd6760861b1a852b3e37086e3159e3aa45fa8bfb0c6e2fda4fcc44b013e1b8c2478ef5180a468a225c41307b604c432e86910d121b944fc866d0bfa05e47658d3f0cbe112c74d4d3f8dc235246a1863b1a7d112e731844b0bbe45f24fcc09f0dc6123c1b68ef48897027c3718371059202647838e62849f164424e4131826205e490b4131849e099c028865d0dc21b8c225817902ee27e490780ad1dea3814050858b09de01ac03888d31d7e373476081311ae52fae27d858a9217104c370858b0b0e13542c68bea8e5b1184485444b849e099c371836d089605e477a848b1d7d) (ReplayFast.packedGroup 6 0x11e2168d1f50ed50b360298402850b161c2c484b10aa5089e90780c2828f351c6314145945e1c1c52a40c3818605147518e0902fa3b02061c145025e1a543448ea3050a0bcc061822700da04c437086e306ea397c90481470292009400c82cd05a2368474d8dcd1bda02a401b83650e6a3a0c30d823b1d9601dc13a865d0e7202840fd8ebf107e123c2eb87b11b923b1a1b2c14506ea397c1668dcd241237b401b812f05a2089c74d82851d561b84371806d028e00940a486950d123a8c17986910dca39a416783651d0608d41388ecb0cd617d4764865b0fea2f2a1b2d1eb04761cea166c375028a397c7518285044e0b340be86e90dca1cd412f86e31c0638046df8dff06e608ec553836515110b360a2812f0d2a1a24751828505e6030c1ba8e5f0dce1b94166847f08950dd60a2812f08ae0dd40a24285828a3a8c37486810d2a1a241428207041a0be426e8121058a1a0434486d7064d1376097845706eb05f475181731bf50a160988da11d4604c40be8d88844f05140978131044e1cd414282051b4236ac6cb86d90c3602b426e8db88567009c1eb4227828a3a8c097806d02621ba434086e10d2a1a2437182f906ea397c0a380250e42089c1688da11cd237346f68e83041e082c73c8eab058239343ed82cf0565089e03686e10dc6051c0128721015a397c09780c31d46137411342b3856629aa390c6e30f29089e37386e508fe089c0be8e0889bb1b84371806d028e0064097826b11fa0282225c72108950b36166873686eb0514097837508af3a1c1684375828a01b437184dd06ea05140978ea301861cb46e3422788961c8c2208457044d1cb60be872288af0b4c730861b1cf90dd60a286d904d6083c22b828d1cba051475186950d120be4751812f018627140be86e31bfa37ec701837505962d9410f8a7e8e43110411342cd859a0b4c7334227844e2dd236cc13102e6363226ec265169a08d20a2c1310dd21b940a2873509ba388c6c58e1d1d2a09d436c8e1f040e08046fb8e211c32096c717837304721bf455346d989ba051409882051b1513760a2873502621ba434086e10d2a1a2437284dd1b423b0474187211d36081c10086d91d56393412d82bf04721d2429a8ec70e5a2b5a3a4ca7315820c2c54c47218262273226ec9f9028a1cd437486810d2a1a243728765119e0cac390820704021b6412d82bf15161f04338872d09ba2b54179874916d92b5637286710d021a2436c86910dc6046c56a85f315f60dcc5ef8af7061a267a57dcebb1d66487c5f444dd8dc63a9c26e8ea91d4219646034a8b8dc63a7c7578b531ca11f0634a86e90d020afc19586e10dc61f045b7853515162bec11c8e4a96df1b8c75b8e5916a70dcc11c8a888f833a9474c853515f51c86467832b0eca051439a81310dc21b8c6cc872116a61f040ff8d9d06e62f5a3e0c1311b321ba437086e50dc6364412d87c096db1b8c75d8e1506e60b345b242e180a20b840734b5382621cb46d94721826236646d586e51b7219b439048cf828a1cd43b281310dd21a0434a86891b2e39fc10382010db23a0472382bf06e6379c1599221162d1d960a2876516a608140988dab1d1636e23b2c14502621d940a289f916a608144674b6780520f5a467c32b015a04c437486810d2a1a24467806b03fa080c6ce86d9057e2d9c57dc6e10dc62f5c5fc830b15f5233e0988daf015a1b9c37086e50dc6361423f8461119e2f945b3cdb3091e48ea5a9c1450e6a04c41028d9693f3051439a89f902f23b047418b5315af3b2c30d8ecb0e6a3a0c74d81311b421ba437282010cd63b24726825b0cb608e456b4b539c761b9c3708ec51806123c2d08ec70a6a164c546cd390e0e3172521c3f309f527e60a2813102f227361028da08ecb08146d5465d891a30220a2c6e5028a1d947118e291c3e197471589cd1c6a19b432f8e351c361a4434485f51c66176c6bb836517d127363708e2b1c36388c24785870b16163426a8e2d02fa37e456a8e270716103c77e83df04e245ec0d38e1c8cbb1d9432e8e228ecb051437281791d823a6c3b289cd1d8a19b47658e690d221a240bb8e0515aa17f475f8bf70bbe04d45f449cd939a1d9634886890dca3bd424781771c0a2b543b249cd9d8e14d47658e9b0d221a24372866b0bea3b2432d8d3e921709c432a4227844e0d745cb47498dc60cac3a447f5977a18ec8fd472182621b8c6cb8daf0656186c39047c184722a2a3d6c70514791d9633885f90c95089e37086e316de2db42208b66828b1b9c37286e3044e01bc5a98265046a006c0a287ad1c4638a470d8e351b821d9491587c11c5638bc23f8e3308c21bfc2ed8cec8ecb1a240a286910bfa1eb471a8e1b0262362c7148e23044e2d4c37386950dca083c1788e2108fe0b2c3b247ad828a1b8c113806f04ca08d400d86e502f23b2c3d683db24561f0474b8ec50cd23b2432c8d3e8f5b05e45f38e69028a3b2c75f85df0d121a442fe81311b42089c10e92111d821b8c0378265046a009400d8b530dd21b9c34a86e5041e0bc4073847f1d8a046c230816b1b86290a3b2cb53043a1d943fa8dc50f5a39ca3b2c6e10eca2e923fac5df1dbe374c3d6c461172618ec5cb4765977611045c842278d221a2437181451d2a05e40bb8ef51d8239a47418ecb1c0a2b5430d85fd1d7e089c2ef81351801)) (q (ReplayFast.packedGroup 6 0x9240d5822c9d1b3f8c01b902e9d17010c0344e8786ea20c47434e89874a452265fc7010e1a321a65bc60f0c1632fa302c6050c12180465b4e8786de09a43378e839cfa3a0674087030e0e323a740cd810e22324a73fcd1d0e0e312273ec7090e021c346484e798ac6167273ac3eb005537062588dc09ce716ac2e24e6f9c9a028403691a49cdb118422f8fa09cd33ea40818f8e9cc702947d34a5f8826297c1f245eb8c3617aa221c02f0885398629a84449cbf10a420f90769cb317bc0fd4e5194ee01da429c03d10a5190630d86409c9b01bc13780a09c6f108c2608e3700b1392e134836e9c6f38dc069459b8b3605840ce400b80161caa723c04b005539160d2823d044138f604a80930ca138ee2ec83e09c6b197c1414e33816e03ba717c48b080138262428e089c5b0a7c715c351058138a635f83170fe5389e05380889c4b16a42e14e23894614042624e218f82200a70fc5630b3d38762af86f69c37157c2684e198d7e1fca70ac4b10a9d384e34b85cc9c2312ac2654e0f84de0dba706c57d08a938261ca83fc9c0f0c8436f4e05857219e42e243d98c4a19c21e7c3cf002a0f62701c38f07a138068e08dff8d16173a6fec789056937ee2ac84ab099937e615091a49bef034440285c10cee130a6f7c4ab09a137b61e384d09bd3075c1614de78d8a13fa6f2c4a9099d37863ee84c29bbb1a5c2e785cd00960e441e84dd3895213326e6c29f058537261e385d285e71b1407182f29b8f1f743cb4dc58aba37026e1c0670875370609e854e9b7f16cc0154db98eb21f426d9c5b30b6200aa147c287051d36be1a586f69b57064c0504da7819e055a3a8cad10ea1368614c83329b3b06ac1174d998b5618826cbc4a50a750dc6137833b06e1364603580a5014136362ad85529b1701240434d89a452302c1c791849b0b47fc3d74d7d871610646b9c3e114bf297c02d4c098916139c60485470326160a6abc035084a016a6a3c56302d9350e01a840d07c2297c02c4d418082021a69fc0b702c934f605b814098c718bc2404c098a8e1c8a603c69d233200ac2d881e0980b12c42ab857b0a99300e096845694d70e342778a6a9037109c36986168bd708e40d2881a8bcb17942f5869c98031bcc334439987320e5c34e4bfb8f6e0f7a5fcc351057d2fde2b0847897eb095c1e84beb8c4e19a25f4c80117cf1fdc29b4be5a31e16725e1c2c908ad2ef605681969777068c6ab8ddf03c929ce53981ea97670a7c15f4ba589160b325c9c02f083e11945c8c05914ee01e25b7c7330f4a12725a9c36d06de0d345a94b6d809e02825b2c5a90b892d4e15391a4969b165c24c4afb870e0f7a56bc04b07a12b562eb83fc9583123c42842ed85da0b9434e4a8b84ee4632539d21907c929ae24583fa94ab0a641964a2f88ca01e24fcc09306dd27361c683d0938b00a41e948fd8d3e1bda467c5db0cb646a40f348538982034a428c2770ca5213e1c682cc909b46640f048459bbe47aa41fc71700b520f6246838d07f920ee352869f064d20de38a877e906b09dc12ec48d0141096612e86f304b120ce0af8084906309dc1b7482f804a02e416081e08fd71fac33e482b86520da2412c38d07a9207e140871104f92076164836e8727057c0b086f684af0e4c1c8869c84ab095c12a481ba436088a40cc0e905ef1b1417842ef85de1a3c17b43118da60c42409c69f2325203e2b391ae90131b8c8d84807885246821bac69f06e90b8608e82e09003211441d47e9908a1fa23c7c8450f1d1ffe42288068f8b21443e247fb907e20623f6c83f0fd91d6e41f875a8e8720fc3a14379909a0de23ddc84d10551e8642687ba8f131e843c447738f421dca3abc7a10ead1fd640087fa8fd720043f547e190021f823e5c8010f951ee640087b88eab20043aa47f1906a20923f7c83510251f2641a87c88fb720d4404471590a61c523ebc853103d1f06429880e8f3b1e7441947b18f3a20723d5c79d0fe11e963ce87d68f2b1e743d547918ffe20c23b8c7ff10351dae41787ee8ecb20bc3c8400b909e002a3acc84f0f491c6642787588cfb20f433e4715906e19f2005c71900150de638a800a844b0de411247498ace475239dc349239d1cde03791bc8e6b01bc8dc46dd8d3e1b72229c07108a50236035808c811301ac04445cf8d42173a161c6a505850b1635282c488ab01c422a445980e211620fdc05103f508d60378234845b01bc116422f80de08ba118c06f04611cb60379172846701bc11943418dc60d02266c6a30999153e370854e8aa31b842a845538dc2154a2a6c6e10a990ff602983fc81db013c07640ef809e03ba034c04d00d1021e0358086810b01ac042408b80d6022a075c04f01d503a602780e88b9b1a842e645d58d4217522e8c6a10ba1174e35085d289a71a8c26944cf8d46133a268c6a309a10b0635282c0858f1a9416342bf8d4a0afa1a3c6e3068d0d0e3718342867f1b8c19f472380da45aa0a1c06d0285050603681408aab1b842aa43ff80a60ffa200c05308010fee02983fa8e4310f411346e78d764702372c6a523391b661ca91968daf01448b24131826236aa340c1311b4d19760988d9c89bb04c46d0425584aa1bda073c04f023a039a22bc04f01cd112e41a8770880713bc2ce4165809e046c073416382ca1bd40b143758d7a1b5a1b2c62b077a) (q (ReplayFast.packedGroup 6 0x126290dc5df03cd48662b4816ca42f1594268521382b6021a908c15b0285480625284c2a2eb15240a151639bf60f428a9c2090b9d44ee2128ecca263054403c511f8d2e1342876c23f00f5428e10f9166a0a71f8c3c482ba9f033e0483f9052a10306fc15d8ef90b8d41fe20b841908264582829cf8100a63cda7c0c053009a46ac7c08053009a46ac7c68053009a46ac2078f888eef1c643bb4f8b8c521bda7c2c3691ec53c5e6d884151b491c8600e800d0d461a841ea41318e4204c249ecf8508c63c5a49cc9390e0224f279bcf37085210ac8aa4f37a29e10b48a847258e4a1b526f6c5af0b9d361634b868b09f517ee35291748bef17ec34585f69ae715946e94d43895215946f6492181360dba48cc1bf0b8d240e00480011ae524062d687ea917f18942e6486b8eb21caa433c5a90b8121966c2807890bb1c3c24d409d90ce2174432809d00a601347c5841322a52196480886b10ce0244027804d10ca067c90090551e7e03d480b486b90ce21740298051009e0134192890120a6447c7c5908121da454c167841311fe22fa433d1591202219c35e886a9203014c026843891ff1afc18e87f291cf0e1c6a1486d9bfa389242ec85d013b02748e0486790ce21ac47f88e690cf21b4435886511fe1454433486b90d6240c49085231201240e2868511120521ae43688650a1221aa47fc053009e12a427d48e791ce147428c890291cf246429188fe813b027435e858890bb014483f90ed009e42044738f370dbe026c0489159033e428c07d831b10ba0b4c1b7913aa0ff013c83f88e709b63cdc08186df22b20c6c029805121ce026c42e82d306de44c28acc3250dbd3cde029804f009a3e2c79b84db1efd239e027805309ee239a829c09d1d3e162207ec0fd1e313fee0798f2c82273fec08980fb020e3ff27fdd053201e04047fd505381ea04348295157a2c6455c2ed9158a2c717742ef9162a41f1e0415b5209837a09e410a5201920621940c688e0a2eb0d448ba51fb819a032c3c387e11db5239e490871311cd47662d785f88fd71ad43f591d8a2fb45f40f341bb8d2e1a6c0dd51f986960d028fac38708120f7a8f4c499107f20fc3e951e78082028c03447bf88be11141d487a70f7d478e24683fc92bf259c4b1830b12bd475604a80930ca9473e23891bd871e114a2a3c54723c146e61b98282a3630d348ba51af814a056c04251a989660e7434e51a38a9213f28d0c267049a06c4117519d817613ac077519789120e7422a48818fe21fe2425c43d0c3916f63bf87890e2a212c2de86d490eb465c43a80cd1101465e06480c71151464e02780e9003e028284cc0752131463625491818d8a1a728bdc4ad07a545ce35f831b0fe545ae1d28ec98b56170233ac6c509f119ce33986751d91459618a8e2ca22b0e8c30785c0a21716bc2e650c78f96202a701c5cf0b9a012c70150a98d8a13d284dc56f0a6d0f161d983c5005542660ac91c9098d0ace00882b2a12701240465085a182435430d90dea0ef16ac2e18dfd9bfa20320edc06b00de18b40ed8260a0cf419c86682d3221541d63ec87e509c141c60648eda9f7719543374fb7a0e23eec22f8fb6a0e311842319074a0cb445483882cf21c140ae1cf8de09fbf0264038806d0d1a16242aa48838ac2220a7e1c3a71f7f19f4785c7e109853c1e3f0867c9dff15a423f4ebf9d7e1e1a441c62711053bf62e18ef98fb61e1277ac1d304b13bce14b80c7056d3bc614b82b694871b045214eef8abe374a776c23d04723f7a455cfc9047642a2441c07100d611fa43ec5ab0b8521de220853690d301c4036855910f9216e43b888310b6033c43448838192031c455487790aa21dc06688829dcb3fe47c7814d1ff53b7e35c91ca9db7128c28384c49daf087c22090fd20ca0b4c8634ecb8b56087c22086209d93131475dc2b71d471e243f1487d8956154a2bbc87d0aee3a8c00f845701de025c1b48ec91d760c944444ec99d3e3b1647c8ec18e0e256a75dc11d1d8d21f62bb887d003e115c0778ebb064a3a7a75dc8c906b223e2199c21f0666187c75bc7f10f311fd63ed85c08aef21f42bb87f511960d7445e45779d763a8c75b809706d23b04751887d003e03bc04780710aee3b14602819d1d8f01ac0368ea79d4a3a9a2bbc1331d8e157c2bb4ec780d601b47df808f033a42140a890069d83007c0778eb31d823b12752cea52022053c7e14ec58e1a23aa760c01f01de374c751887d012e01ac03683690aee21ec45e813311960d7484c90071f7e054484280e721261b4c84d45778aee1fd61ac879b86c623ea2bbceb702660a6c197879b0fea1c3447284a50a7215dc47d4ea79d4e421275fc7e109893aee38688bc9d6f1c3443f4eb380e201b425885529d5f00bc02c8a7723013a8e7548ea29d57025c1b44ea98e1a1c0447d4ea3803e115c0778e9d01ce064474f88f91d431c4c49d4e9d80d601b40b148d585fa23e243ec01f08ae3a7443e806b00da058c0c888cd0e26235274ece9d1d463a8446e4ea7a00e05447df4ea5829605347cf4ea38e1a2332750c01f064a115a74ec01f01de3a7446e8e9f8d7a1fca74ec8cd11760c1446688bb012e0da4035806d11be0d7c8498fe1029e40aa0dcc049011106de0db81b90d393a6e34e81b923493a66053824d01113a5e19d81409d2b12342004e9184ca) (ReplayFast.packedGroup 6 0x471624b91c51c4549f62d791c8a3f31af427a51c98d7617ca8bcc69f0dc61a748fc86bf06dd426e3c182ba92d3033c06689688b2714642c9450b8a16148464f5065894a426a79bc4b50d39201e79b88069d0312946cb91c50985379e3808a3c9bc312d40728de69ad7033c066896289ff15d483241dd891219b203fc6e10ab601fc1a981dd0dee092e34f8e8283bb092c2ad81dc849701c4228844f0496020c1a9813b1ad608d46f0826509fd382e70587070e26354a705cc7f0e0a31aa6e3c7070e1a303a6bbcda1036a0a726b5c01b03560a3c131424b8ab604f40eed1790a9d01fe2ad807f0a9e1a140ee824b1a1334246258703188d342638387111a352bbe5778c918e0e1c4c6844aef987e1c14625490198761c1c67f45fd9a2e1c1c62245d396761c1c58341dd80fe382c454855b0a9e12e434b868d0d0a128470a844f08a21b8410e8071087a2bbc740824b24fa32440ee8de10356174c1cf83bd07f617f411b86f71ad61c1c3818c2117ba315c6e38c830a060a6437e89009ad735ac6bb8711184a321c8e491829aef30346648d7723930a648db85ad0d6a3c1a6b5cc5b0e2234d2311c5ad0c76188a648c21d046e1bdc64887110e0e303469a8d6b053217d42d58d770c421ad45b04c9199221c0c5ee8c5718f60a6435885ab1e0320044118620992331fc8c18c5b0b560a6431085f51046321c35a880084a33244388871304a1324664887050e0631c2648cc910e1e31d2761cc5b0e0a313a740c9390497156c37086f7049619c2458c8b116961c1c5864dc797ba308452a8dc7236d31be1d291b695df01fc2ad854f0ab61b8434286f7049619c43b0c7610e0e2bba3b0c761191110fe6378707087d378611a809b005531be6f08c6e9c830bec3f94e0b8ab637c62a786850dc236ba6f5c2fd1de137863828c8c9bb31e2477841dd879607742e94d5b877a10da03fc07f0ab616725b0c801104524e649c87030e222c6249ccb610e0e2c5243cc7010e122d822a5cb630e062d7a126c8790e061c245b1407f849a01fc2a588af1d021c2412848af851a49ba2a5c6e10ab6152c22789390d3e1bdc12588af0d76242c335493984a21c0c3888c7484a3356c3838c7080ff156c370834b0dee08ac09f834b049a01fc2ad844f08a201c4241893924fe094401549398d3e24e26e5c5150a2e28fa6cfc5150a2e32e20a9c0cf099247240a94d87a0a613224e1c71310eb312c145c7011891093612688750515246e3808c7e91631c4c3828b18915f1a7c37b81b7049608d4456c2710cd522a60d8826d046921e65b0870116bd21d60498235004a0502390c5150a2e140465445938a2a14044e1428b889e156c12686e10516092c227926f1c810a2e03886f7250234f4145819d0b250a2e761817d1c15093603f854b0ab6113c22886e1043a01c411b834b027e0cf419d822b0dee093493f828b005513fe0e882628517120c128c04b0516098a126c67f087a013c028805305f213fc34f8483073e1c84202824d04a237ac43a8879019e1c2c48d487980a2013c0268a8310f2367c6c982d31b0d09466e581811bb10936350869f115222bc78088b1115a16ac31084a31bc2208a03fc55b089e094403f824d00e21b8437b869f250a37c4944cd070e0234226f8c69f25124a046f5cdf1030237aa944c0cf14ae4a1e3808a58a50b2d24941c701169549fe11480a0849b09343388e41a4fa49fa2c9c5930b1e165c720528184de3a5c00c80a0a4ff1c1438787130cda324293ec2710ca13c0628b85011679164e71f85931e0149ee28a8517164549e658b92778e022c62776c5170a32262206ac03d01a91efe1c487be91573bb4455524b8d32492a921c6ab248548fe035923ea4eb02b40cf50ed807243b28c6c6a3231949ce0c88e1e996f180465b527184d24872937c6270ce12a0e0178a82a4c7157493152538ab2494a898c03722613f7e35e8fdea4db17fc7124e5984ea39626e0c55d1b814936150924c83b70d3c0ed472d84da1cb2933c6290c4e496c933809501160224930801508b1499e314862724b648a422a9261002a023292dd25b24ce0222935c38f09a149a6107866ea4cf004c00a822f013e1152932c5df22f9498e09e8550a4c31bcc378925f827a153c34d91a4a4bb1bc42ce525b81260254117802908a94966247925784e2028292ac1bf0489494e09e923ca4a30a9c1784edb819a3b6a927c68d238149361a4833e81ab130406a524b86820d1c1a58736906702944194903920607aa924c6990bf145f6481917ca48f0d640c59010a24b446c892861b21ed25f6187830b12f949161d38e72a487141425184e2a483157c2664f198d6a1aac3588d788223044478c51ab815a168a83fc60d0c0e18446b04f379e6e46aa4c0c98116060c344d4498186160c3c4c048079e6e3e244038f8c9e6f41fc79b4cb58bfe18343058cc08c0b32e43028cb49ca300bc72851df89ce477a2a3c0bf0a8d48fe02680a3151535060518d40a47b12ac2a752378b6e00aa91ac38908be1112919c1911b5615fc074473583621cd2728ce5100ad48ae01f841d0b7e0eaa910c0b71add3e2e2b183531f1519360d481fa8c97192c04f864ca43f012404250039e4e04048014db98836119401d83871b7247d43d792270eb21f4c1d48519093136e620d84650076141c28683a91b72))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c6f8924508aa200c0148015071e1f5c0f090b50df21872261ca29253e29a452e8df1037e0e9c22a9245005200541cd838f101607848fc90b1216a1f8452884a309ae130a514ca470e0e28a2505ca0f0e0e282a566c4691bcd2abe18087c39bfa49122ccc29706020ad22a1ca1b0e0e284a234c55d069a497a0a9d2c50452054c1ab80cf087a0dec234854100ea150c383843f18f2155c1d387cc8a87359c1d387cd0aae10fa2a0cadb0e0e2a82234c22919ba4b2c6728cf10aae11a21bdc6c706610d5e5ae87071625054e9628152856f2b7c3828ac4849337b42fb81fd0cdd054e3e180cf115a4a7c114843d2592054c1bd87050b321bd42ab85410a860d0c8d28357052a1a3c34c82a7155e01d41248d51175a1acc72082b70f0a1dfc3f8878b14da0b546a681e30bf12abe3828cdf19b62e3c55785ab0d661dfc38a84a323f2334a2ccc2290f860dec0a9843d2592033c5668707185e11a60df82290dc64ab46f888fd08aa00a400a839b03c2153c81183350dfa406a1bdc153087a08a445687c32592033c94f837b0dea155c2a08543234a0a5434782a719d201d41248d531b4e0adc3c287870f921d54234859902b1369e17d92c699d333d46748ce1257a1e1c3f08e2323f233521bdc153087a08a43e192c9019e0dec566c07504922a762ce8e0a86f74a7c67a8ce9037e37c422a8029002a0e6c8fc81e119aa407481184d72041054e21e8229115a1f0c96480cf2596054c37a85570a86469414a868f06f61c1c233c70515350dee56f8acd158e0e9c72082b70f0a1e1c3e487e108cd054e11487c3087a4b2496580cf02a61c1c54e83a70e0e08a43718aa51be223f422a839b071e153c81d83350dfa40c20a9c2292596033c94f86e315be2b3447e83a7154e37c422a839b071e153c8fc9035207604bc19a8abd09ae40c41bd81528f9b033c23587c70f9a1f743ab84c71b4e1284097854ea5972ac43838a92a5931c34380871f187201d463f8249837e0e9c124471f8e021c7a963c7f31ad91f0e3e192c5a51e37c422a4a6d8b5a18ec30e47c38f86155c45847c384521b8c21e929711fa4b142d592c7074e29b403a846b0f861f5c30e8633180129b653d870714d94b1e597870716094b16587870716a14b0e03a846aa4b7496c1a6813d02d54b062a786850ded345e3808d1699bb33743828cf0a54f1e2415c4aafa57a1c145c792a7155d4af65588b97254f06fc14b82b8a51b12240504cdb99b61c146744a7594f61c1453a4b29965e1c145944b4596a21c145a248ad845237c422a8029115a08ba6f8c4890cd10a1e023808684530d2c371928d1be208a495388fd0a860d0c8d282a7050e0dba953c28b251a08a41988df1254d4a1e3859286a54f0d2c8e29297254e1a8495e92bf819e4abe9578de78e1a379a95ed2bf255a4b0438392bd18f94b0695e8d6ca57f1c343808c3918fe4af61d392bd248a4ace405880d0f121f8495982b8a57b06f495dc28d04b54ae60fa85f8850f024c04f828708aa097c00a8086a56f0a340e9825aa56b18ec58852b38cf6131a958c7e10991209e3558c5a84934914863846a845308a4145869f254e2bba114d28d1be20d2c37192b10d3e23f495385410a86092421f821d087a22c47058d991046209c3ee87cb0b2a08a452c8707146108a637380cf087a08747058d9910461ffc3c1822b0b7208a436b917916fa30b4778924505f606f41468212a2f31c1c6f58bb0845308a415391788b730e742dc45958e261c1451e8c39019e0e9c233c4c90b2a119a958d1c50aae1672957ca690e0e28ea956cc370e0e33d2124c6710492173c8cb8668a557086c954cd4104c540668069019029a3eba953c5571b5d4a9625c813f0a9d37660678dd8a5470a3433852a18d8217ca94fc395090a115294ec433008a10e26f8c55d027a37c294cc4890ca901fe03f834b253a0d2c94c529d88e64a72946c34b0dc6156c946449798d2125c62d529d851a097a94ac2770cd936be3718dae976b15d429b490586022ed2470cf811209188e7c088e080ff01fc311856906a6020c94e929523c205aa94ec56906a64a66371928d8dee1a7c6cbc59d2389303660687070e02319a606cc690e1a352a311d28d1a124a34311821d087a24e460687110e0631a451e8d9717c13036606870717ba31946cb8a38981b299c6a48d9718194a3694686238c464a6268dcd1b0e061c0468c4d1b9a361c2468e529986961b8c577856111fa0a2e944870705154a26625870d1a39270e4e192888e1f1c3c388870d0e263562387c70f0e161c24638470f991e1c3c63946238696087494c86230e3b15842ce43318e3a1c1c1984623887e188c8e2d1c525371c2c386870118e947168e287070e2635728e2cc930e0a31ca311c43d06ea188c38387131a72349c25286e71aaa16b435a86211046200414b91731761188e76184a3238a31d462e85750a6e1fe43f886e70c4631b28e2c705147a31a406791c4a5331b8c458856111fa4a5e94b92778e1a49da94bcb630e0e2c5a941d2970e164a0a94bcb490e262c5a94ac025004e08d404f8c0a9b2f04cc6cb91c71b414a369468668a527131c948c7e110154a36244827125194a3e1ce838f0b9922b613288aca51b08d40148c0aa5171a5c34584f4a50b0ef48855281873e173293fc8430f02034415b867b0989) (ReplayFast.packedGroup 6 0x4e417c4cf19ace0e9c6784daf9bae10da22cc6291b5d01fe03f8def1be248a42448459216f1bc433444599bde01fc6f890b708b137c631385651be2302c85bc39b24d537be6fd807e863b15646f742f985f2494418e80e8a16b06fc81d50b3a34a0d04137822ea163470c24b509b8abe1672832c4270842105489f503b8ffe16562ca85c4a06b45c436a50318b66072c2e750238c4a442a810cc3900ea2a9a7e8c2fd15092d1e15b8e728b2b0e7c26841dd8ab212ac02584d082a71894947407f80fe16547e881dd02a61b8c3138b4715dd01fe2ca862700fd407631286688b2b054c91481dd0b2a37c280dc625251e11627f7c68f0bf13f460ee828a9e170dbc19f4da7852e3f0a6a7cb291d9131ae2518b45874a45ac594cf0b101529d62528a29819e4262436c30912ed1646385870d18d507760ee86f10b3a16423d6cd532559164621f815303ba189c22c839d245212248d691c5239218a404f8029045e005431281e1071e499c21e85910f5a1c1c3828e0b18da2a6c616863b037e0e9c85c47ad90da200c3828b4514ea2ca451483a7248a441411e8fee8b23189c22c839d245212248d691c90c5200a400a862503c20e3c4588e0b0c4e18a47e881bf0b2233846aa83a7216242e42ec90b68b231c4c61c83a7216a164485941dd82a61b8c6d3869f03ba353c2b08daf168d07766d3869f03ba353c3d68fcf8dc646c2436d1c30fae21b273ccccb0e0a32c26d3c1dd238a39e49574d979ada1c1c63e4cdf80960f5266ec3a71bed2cfe033843883bb077459f81530dc60cc421f8b479be22d1c9144cdb829e11aa59fc153167e4a3c6f88c0a967f353c0ee8da7019e054c371843d19ba1c1c3828cdb0ac22cfc6cb4cdb9c16471454d81bf19be0ae466d82970d7e2df266ecd4f03ba369c0a986e3087a3f3c6f88c0b005200540f08b4719b92cfe59f85a099bb033c7058fd1037e408c80f859118ea45cc66e4fd1954e1c4c5634fcf8e3a47127e6ca87157a036c4bc4fc980ea05620eec15300fe48a414681dc9d7f08bc19f4b3f8ac237c447e8c0b167e362275dc0a50109369e0a986e31a9e01fc6d34dfd8192262a6d3d29711622d1e6f88b469a9f054c672cdf12451334e33f86830be532ce57e9298968f302c6c485610b4223f459fc015106521b65368b3f20ca2d1a19ac70d152a31046218b77037e180414b830110d9054e0a983350b292a7617d86de9463112c3f882470c3a09e4319866e8b2b497457745439a1e1c1c6204541843a366219ac1530c4e18a421e8cb30b2a150c31386f106ae1504518833519e229663838c32946318946b3870524ba353a2a0c6290a8116560a986290c4e32cc21e8cd319ca369c54e81bf074e49146ad880b0f961f842ca87070e0a497451845958c4e49742ca8a589b7f3aec2644a9d82a618943788a9c9b4f054c6d387050e0e189c92e8c2c9b4f189c92e8ce10e2630e26adc0cf256639ca6a9c70d187135360668ce9a562202a672c15319ca1c1c382862924ba2a6a672c629154e18a4378871319c9334e0a9925d116132ce378925b24c130be1048670980f16b45c7c2970d6e1c525adc2910ce10f2e3018b56845317542e783cb1b7d054e11481530ab616745774469852e0ad215bcef9057508a60a9855b04520adc2348b8e95fb2bf433848ed96b619c2234c34d0ab6113c09e84690a9e1a6c1a0826f045e119c00d8e4c856f054c2ad859d056d19f68a987f2866f0a9c36182f4856f01c4371822902a6156c95282b70292301c3508451087a22c48e2843f0dee033c617867d0e0a23b465984b10d7a38543f9833705f61a742d985af005631b41e58a6d0baa208c0de909a99671c1460c91c51d8645cc25186b10a062df426282970fb21f8c38a8789196519f661791c51162033c1ba8c75238a3b0c8b984a31c462e243f187e1052e1ae43c4867d19670ae42d381bd0b9d30be8e288b106ea1c1c3898cb3019e349c8b984a30a063afc8bc4c07877a120c2e68dd70d32356c02986a1077a120c2e685d50d2e1a2c0238c06856f054c2ad82b714a22e3e2ce87ad971e1eb45184b8f8e0e1c4c52c4a518dc60d3409e92c088cf01f40b542b782a6156c15b859d087d0ade114815314a2156c21e8b8f185e334c67482b7037e1674067843d19be0ae414b8b890e0a2df215bc59d0dc60ca415b88fd08ce460a674c59d19bb1c4c2d580cf19ba45e2672c59d158d337e2d58cdd8f0a1fc430e86330cd1336e72082ba99a745cc6cb4c2f8ab62a725d6cebb1db52e3e067843d0e1a1c0463f85ab154e06fc33486330c3a208c3c187ff05761b3c2e1445b8522116a566d2b5163129462ad859d116128a65a5863b168d282e14b82fd056922b614b82fd037e0ad23e6c3a7037e16a414b82fd1bfa17122e9c46b218e171219ac3a700ea1f320a9c8ad08d2054c19a8a4f0e0e28aa19ad2c502a6174c19a8a0a8dfb011c04643358e0e22b423482290dc60a2c5778a951be2309c620855708aa01d40df88fd005200541cd808d03c2153c7e883350dfa3f22505c153045222b426185d308d2334468e8ab91a1e01d40df929f1be211540148015073602340f091f91fa23f3467f84d71f9d130e363828a82a722b423481530986150e5328707146d130e9628229115a11a40a98543159a282c21e8a2909861c1c51985ab037e)) (q (ReplayFast.packedGroup 6 0x10cc8d6915a91ef027417cc34d0ac64b6a03ec2f9069a47e404e85630dc625647418627158e17ec0b48a5100fa303494b870711ee2a9462c85751cae056c8c785a09caf06fc8fc8809231e395a0b4c627013a0d3409e8169003642ca4acc09d0dc62b7c4ac8e830c4e17ec5b181bf02d23956528809d158e0d062b192e906812946313918b00fe121c6c44341869a202472a41698ac60d3409e8a51068246940b4857d1c99113e1a6813d25fa0d041b3844ea057158c2d242f985f2027497f91c10d7e12942998563069a16742d2856b1c1e162c097815b090e14e423d902b0fed4bfe371834d013a158c9838d08a5e706f40df8b3b06420afa6a4c0950b150be6371834d013a158c98392f305f20d9c2278d48a5e702741a685630dc64bf49838d49a5e61c1c3888d48a5e731a4931c70318c9113e1a691f9013a04f4859816900360284227857d24c54ba60ad85a498eb0e9464e4c27984e31145bb8c3b22da16ac63a4e9b8d723a6c45652378ace1332440c88122d92afe55f82b49cdf16d491b45bd8c4e0eec23c45818d5a16f20f7c5b703de17e2233c46725f90ed68b483b509a1119e1a6813d096237042ae83412166154c2c08367003600a422a84671cdd4b6609e8e0ea4c3324c1848a068b2b1ffc3c182b50cf216525d4cc6705fa2ea290cc1c903aa0c4c93050b1839207540154fcf8d8607d42da83ed0bf13ba61f984329d671b1418c91dc813b02748e24e2b874e33a49224e0b874e4914948920099c3075416245bd852e0c0438a8fbf0b7a210415a85bf0da931d68dd87f697cf0a443374bb1863e38aa5bec8050fd221f2563c6271f9d27b621e8d98906f3a8c2634749a5d239ca24bc9ed087f0a5c17f8bac862f4a44922409da5b2382c1ba849717ce0c5c04e843f19c22a342209173151a1d2441b8707094e313a55fcef91ce520de2d588b1151a1d243838c4f16fa15d45634749906e31d224bc2a1069a4bca191d2911ce50c5e38287130646159c5d8809d18d230e421f8441062e374c3828713154e2c640df843f0b563b0c24b87f7157e45cc5c4431798d21d2418b4bb18646159c1a686e317610c8e389870517ce2bbc759832318d230e458c843f154e0e9c22085ab037e17141ba90b110051c9e393880286473acc5f387130e0a0d34150832326152ca659492449d6702745f3c34d0dc615a45d8d30704a1027604e930296971af49844ac7a3762f9a41bcd39106e2b1a157c34d004a0aba41bc5ab1762349c5a581bf052e129c35c883714153a6e14b88368103020490c4ba780e23ba204ecdc10ad6027409e85810aba1b8c1428dc10b020d3434f84b1027a1af474d855d1d662e9c976c455207700549584ba78aba04f41a6845125fe0ab255fd1bb094240ea4f4cabf174e4bb44f451bb852e1ae440047e9837a0b1218bc32305420d3461c8c5b191a26fc22084a70ada125c16087f7062e1fa48dd8b88a61730e46348c8d137e312c28c8540a6130c843f953078c4e23f2982c5ab0c3d4c0e2ae813d069a4c0c34d92dba5b642ca74dc6e31d3642ca981c55d027a371467eccfd0aa54c063b9880ca5ff02040b552fd827a4bee1a68e0ea5f306fc83b52f78b5616b463b474d8f021d3297ac8810c390976029825ca5e70c8416052f1898e4a4476452ef8c063892976c2ff1d0306fc234454188820e9c9008e810fbe04bc3f8854123494bae2b384d3058a012c12b83d2a5d3470c40152e78ce24b961058436a5c70e9c90085c7a522171a970c3a71a9d4b6696c91c4a5bf13e427d92dd8916161a96dc01325614b6612892d78c4a3804617cc2f0dbd3386616870719c1329e34791c0993f1ad42518fbe8e6f1b8c39b45098a12327c28689c093a7274c6538507138d148e2918ca2a5ab0f748aa52d3891e160a968c4872451277e0eb85d0896712cc34e49d38a0614744ef45098a12148c4e95261869a0a848fc802b24c2026c1b7924ca59f4ac4024816aa59b1a3c3f94e0fa34a383c1a04bad819a2eb2964c44114d94b1e2438454a36f0e848db52b58d824ad2962c3f308714b063128deca57b18942ea52b587e617e2958c16702d6029404452a5894a45b294cc01300520f4293dc1d90ba949ae1858b76a4cf499c8634b0d8a2e146c28f89c695d72c341828aeaa4cf146428e8cb09667499c61f4b1f963e2c8c5a4851516712c7e58f927b0a422c7258fcb1f0a362cca933c521182526064c08b2313920c2461150c793e6272428a89da9a4b47244bd897f060a262267ec4870b112ebe59c8b07060a2b92453d0c7175d1c867c088a6802f01b400b92668a173494390850b19f9349695292991a4949869359260a54b33dc683850f19414a66282851b194d4a3e1fd85f6a3f301b401090b2a39346c48fc91c89a4b32c42818d2499fb33f42848ca2a50b03a4177526b813608ba8aec56f0c7611048ae526786820d0c03782aca4c30d34156802b055f04e485942ad855a0abc015525f80da01ac0b5525b8d5a1aac5bc51f986160bf4184899aa3932e1c17f89bca3630c04186830b131d2ebe5d782fd18e5460e132822e8e6f0cfc39b869ca2f30e3c22a51718ace134a8a9c6c303ea16bc2fa510589421342863c30106162df285cc5f90bea37c624683fa9bdf18ac9424d678d4218ac7e74bb5894e2ed217cc6bf054e0d3419f83410e6a) (ReplayFast.packedGroup 6 0x1a6415f52198b9e1a64162520185460a940154e0b85524802562c0510136382a28acaab158a145455b5201855600aa863cd330cd6212642480c2938f271c4e085251941271e28f8517138d341e5ef8363170d148e93390c70a46341a589c36d05e12b365c1863b170115065668b12889f113c2a051f98d8a12d4155869ca377159c8b484cca3171bdc2b191c4a2db1b148ee515b81c60bba85ed0a90d8a3f0e34d82f098eb3f0c63a926116c53f0e4df8c93061a2c6263ac30b18e92dae1ae835f16d52cce5998c23189214546394b339666146c28b8c188b270d644d345098b2614225e9cbd306c62dda5b8c35f06ba2dc273fc2ab05e1063e0c780a098c715a46314e57a3c2058a72ac55d0a9938361af8ae29c17013c6e2c36d05dd370625c854e9b4f1aa46974af795c20d8c57b4d338ac61bda563c34d05812a8e4dc8c550a22307a0c9caa30326147428189e6954733fc4ee8511194915062a08c48889f2b1c2828ac70a3e26ba0c9ccab0a0e272a0b4c09d0ac60d340b482a723f2113c69986270b4a16740c98aa302b642cc00d918e9a8b30942878c5a9a6705a4692d1731d05347e68f87110e0e281268fc9bb0e0626fa678c48b0871113e153844e95bb144c4ec4ac79876144c4d649e993d2462a559cd191406141c699454198b2141c4de4169813a158c1a685410c4e2b1c2d2859d0d0e05a4707815b154711fc4f4cd89089a46524b9d26b0d8e0c045d747618ec2141428f89728ec32acc28989708e93304c2878c3a8a833a0c2a087490e0e1c0c551474995ba1c4455345418a82308404e454186ea1d243b08d09013a0d342b191c10b4a167434786bb032215ac97d844f025e056c2c5809f090e0dbc23d833f073e087449c81bf1ce6200c40691c30fae1dcc3c49305048233c44f485410a7133c613d86370c6a321a66cc1912055334636085f4824b38cc0924b4b93ce1c1c4d747498e922d2c7414c2b87d610e23a4c2a1013a158c1a68e0f058a04f43a4809f1013162c2ce474986de367492642af956e2aec283897680fb01f404e856311ee0aba233c45709f50abe23386c7055e01f4351834d18562b1c5ae8cd90e021c341988c0d154e30e467881bf088242f44048cd1025e1a8c04e8ac71872158c62d84a709a645b41cf874899e34b4403f4ce1970626e406d8c5499b3119c36382af252d3346777809c994f16ac88a4c7596320c3c4c54c278d8e3494187830715c12e9e10e8ba688cf01f404e856308ce23de34d84cc88cf01f4351809d18562b1c5ae86e30ac60d3437b82af184e0cc494b85ab08ce490426988f709420e7c09785c51006470c60685390ad64972615cc271d052d7604e834d095604f4859802916b9309e04e807d1843493c9204bc58e9245b25aec56324a638342a9446796ba06fc2334ba7887a18825aecb17037e2a92579c38d07fd18c68e4863095b716ac30e4aaf89122e9a528c2191d16084a318cd25162e0c0c57943b58c0635d2157c07d055e1a8c04e8ac7069a0a8416282c123f21b8c0ea820d03924904346916925d6014c21c42af80fa0d3404e86a30ac61b8c37b863105420d3416282c1055e47e404e856319c20ed400e9218876b07241da90b08bfb210c36a4541894a128c68f407d80fa1b1c1988541054e0a84343829500fa16ac5e2870d1cfa2b1c2fe8a51155e12945ae8a7f16ea06fc7054aaf95322dec61581bf155d29465858ae1160a12943568fc28bfb1a1c5638a508a8301f4363833100fa1c3403e85410e022a9a2a0cadb00fa2f1461085fd013a1b1c1a692970a8206fc72a4c218e1a1a94563834d184215063638701181a150461c4c21869a04f440482bf06264bea5e2c4c300f917f60b485fc96bb16ac2c04b29852e4be256dce7d00f92b6685882be95871c343848aa294b312942518c4c86471c243868c4680fb01f4653832314b125661d38c7486471a1c56382a70542294473f929712b2303451881bf06462ac61d392ac92b32b646778d45178a322c1d3895894b301f46538e8294a31a6c04e8563069a04f46e285530afa4bb24acc8ad1d4648020a3ccc90e0e308203ec07d06ea0cc452c807d028e0dd404e8a51069a256460685410e0e30da52cc07d06ea0a2a528c57b1b81051e03e8375028e28c655284678e0e2b7a0a3c4671d0602743138ac70dc617ec5289297037e051a3fccccb06831c1c6114323864648020a3c341013901f603e81470ff125666a5854119e91fe61a6828b0bfa3034198854125591f760c885a48bfb0d3409e90b300260d3404e8563027a4ac20a3c09d11ee04bc09e87f91c0e051c2fe8a3112b212942ba85390fee1f7490083a714b128c62528cf115b62d7490081bf0fbe1f643f187db23861e242e285390cf215ac15c9273019a28024acc70718a91fe647b813d013a0d342b186e311fa18c470389590ff224042a08cd119a91fe62d588f7025e0d3425387f90aea28c42a085390fee1c1c8b98b7523762c12518d173094e1c1c6138b068ff3129c2d588f7027a04bc1a687f90a8230e45588b2f1d3645cc5cb495992b228c469049598b562b0c4ac917309461ac43838c2b16f6369c5854ac399b22b0c6818b43074e128c0df8b2899a31c1c6144a318e0e31324acc70718791fe62d58ab919a24bcc220916d0fee1fe43ff8e73073e0e8c6528a3108ca))) (q (q (ReplayFast.packedGroup 6 0x388a947c6990d160bd2919c2990e29486614a8714a21718941e0910a98c7020c63151c98ac216922dec5650b7937263158dc88b3702942cd50038aae4c7209dc55d027511f61a4900288f711f4378847aa3170b2c3a05125883e00d402c5107a63602727f0c23b1fc1431e14681cf043542f62af85a4a12b0d3c0e782bea0d7173481883c48197033c065502d869e1bda815c26b24392e0e3868b8291db23b4334501b80ce3d7607181289caf04348168f5d01ea41aa006c625001a25de1a881d7243100364bb8625001a15a48e2888317cb19c41488be4890301ac03884809bbb01b4038855296a7039427d92fb09f12c4e36181f515eb039417a4ae99c163cda04dcaf517120c0458c401d803a026c5854ac581be0bd2390c3f90c8e4a820a9c2890c9219ba04dc30116f50076185830515d1005e1a6806d00de025c5a98016801b189481886a1001a0d4c0e9828d256e37b42ea85cf04c601bc34886990d1616c40248bf5013600648dd400d8c4a40c400e800d0b661c8472b801d238a1894818800d0b6604c4350931b0e422c4c3188c7502a62b146ee85af140137763508625263640c4119898107fe1c043838c6718b22a946458c85186e2f7c22083dd043e441a589c567264601ac8dd4ac5a3a60032437cc750e0221bc47c8309116d280636181f5217119765e68c9305fa2d8a0aec0a3011104c62d883b90b99003600e800d20464cc458991c4801b1a8431291c52636007417d902b158a003409886710c4a1a843708d332636158c6ee90310512280432e815d23663cfc2a94e0385322d82500c2910512022450041318c4a19c43508625001a23848e2931b203604c4374801d05f640ac56282891c06197282ac70118e904c68638d33041604c2815d1c5003a2c4e66c863095d7229c57548e18baa173c2d883d08c6318c48e48c268e432384390830b0c45054e0a9901b1caa466a57ac30506162bd24b9c973175d0036312801d05f640c4350800d03b249ec02285cf042e086c348826703f6471498d8e02803b00741ec49778c461c3447045b38c4a0f3493d401d803a159c31285b3204637b42d783b903fa471477790b90d1a13322d9c62523160a242d991c512ee0072551cc870b5a32324bbd2410d1a1a5c34d85cf03fa0824589465d8baa17340fe8209265516ce00e85670c4a16cc88f85cc8b67197400e83b90b6608248e2829103b202242b3918b2646072c94782891dde49046fd84af2036466c32a902b15461c344bb4aa391c236ac49289070a2221ba4bbc623154636ac89288f10c12238a32ec5b3003a082c104865d0c4a1a848e28d33052207640de918b0112159c9918eef12ee057407693088b670a24148801d0ace462c31285d50b9e0f340dc85b303f6415499191c4a0ab0c9c03482169caf21a48dd401d8c4a19c4312801d0b9a1a2c34c85d523160a240fe820916264154312801d0b9a1a443509023238a34cc2b18e570512064c60090950b394156312801d0b9a1a44350918b24f617540de91c51a66395c14880890412082c82a50958afe195282ac36b12ee05748898179212925de0b1930712ed395e312801d0baa082410591c5044f0644096401d8c4a00743384193844e064a2f6c5ed0d39269e25284c6844f1c0438393210515007600e91c52316269c11386e91c050076006801d07a1380e66c82890522158c31286a120560db470185cf0d321a2c5fa800f17c9380e8d981d903fa08241e882ef00460e340749233217928060b1806d2665089e2b186250d421bdc3488e03044d269e14891c50ac6189472b81d907a2008c00e8be492ef058c79e812f12ee1c044d38a0112f241544c5498d86ba263272bc29103720a248e291b3231618943508ded0b9e1a4434c868b0b6634cc5fa81fb008a085c193819102c6395c09253338ac602842be85a09caf06442b1931f1cad4cc63128ded0b5e07d499781d913994cbe36185f8a3171a84312918aa65b12ac25791e0a6571a643458b12a6531a4437b52f3a5e6324a993c5b326294c96153916c89671b142594da79e32369a991c1910b3e058c2a384cca643308c2818c588483087c120531f8af64c740ae859e8e931d24282851b18294c762bd8e14a15742ac7f1823d21ed3fee380870d137d3cf60898f3d1ff63c7a98dc6e3069a34ca98cc3b9095a134298bc06d00de469298ac6250b9d22ae45590f11faa08fc8534f3f80e23cfa989c6e1262529f61af835d14f94c4e70591809b830d6457a413b82763702947c26504614606258918099a333449474551850a15420a9c15308a94c46132822ca61f4754335530d96e60c1c4d44a2f807628ba985c1ab04654c2684a817720d5400e15082c0821b400c08680f71e694c1e05b845692ef26944ff898912ee415610f8d769e7f0e3c01540f381e63cd4083905481e703cc07a8f3e8447186c1114ed99db2030a981c39b08a54bfe07482f4a5fb09dc32a52fb89160ff2929d25315bd4bce60783591799206640c82ee8137466c015809b1f7539562ae84b902763954976d2c70aa539562ae8e550a9e115409d919aa3171b8c1a6918aa5d72db417a4d078d86382c34e4b7196e2341a974c03100b14b6e3eb861ea4e72f8410f8c8ca4d70d6410f8bc68247300c091526785ea498605d869ca4a735fc10f8c0e9e6f1b1479b524d8b9e) (ReplayFast.packedGroup 6 0x58c42d888511ae230c49a88f1248e221a442c885128617fc4ab4885910a1c1c47a488580d601b40b185ff0c72406444249118c96244249bd1731d8924464a08937121b24342ff8910926f01c47228957126e253c8ae892e9c8b17fc38189429283251c381894c8d03195431d9100850b0a147228f33050a250430191730d0125068b989409e6745cc4a542859c8a0a144628f310bba253438388f09e63025c04c8655012e00840fd8f4f0bb247044a548d59192235445b48c58d1e025c01081fb00de01b41b783471e2623144a2895311b217741b18f489e2715dc04b802103f6026403786551e263cc479985dd118625341b188d69e673d1430d8f4e9e633d4c30d8f6c9e27025c01081fb00e23d947998f4d1f820b4c4614e458dce3b1271cc09906ea162a6fcd26b114124ee1af82fd1eb522360fa85f90d320bc21a5c06f00da0d2c1a1485780de01b41a48df88b0f025c1b642859276215c4a8806f1eaa01c47bc861b1f06250404c8097050a194444184391226161c48383a31edd215e35d87f30d7601bc7aa806b064a0c8418d8e39040607fc4468f5904b23d0411c88569c73175c0368f3b00de3d5404b800f00423d2c2fc81a7241a1a643af8e391c8a3d040f08237068a268c7c24e4580de3d540d3806d1e7601ac7898097047a39144d183291f09223600f831b064a115c798806f1eaa01ac10181ff1eb209647a08239111a036c1ba88949277025c010938d124a4e4418d81fb1e96176c7c1806d1e7605e44188f62924b250430186818872241a2c3c023001e244c1eb844110d224c2142c95b12821a0404c80710046003c036893b124a0a142c3855b10d2244c1eb891d074e3dba492c06d1e7601c47bf93490ae224c449284b10aa94e463f98099012e008435f865503f64e3e7c185db1e954e364a586df129a025c18d88f106de230c1af8f62a717026404b86e70ca94e260378f5500e23de47c1861b12a249f44a242298c5608a2951c6f32545447e14686290ce123f631488fc9b9315941e3911f1b914e1e01384b7028236329c2c34f039e096a85bd0b70b394e0e3848c56a7031bb42d2537f874e3b229bec70116494dae6da89f593ea3bea980c2472602171295cc191255d4a560548e8a92f715ec2ce496192f6264c06789609ddb12345b64d518d0619fc1f992b8940b1bac33847478e8e03724fac4131dcd26163808c5a922f48ec2fa48b581660372438c1a303d5152e33c82b48a2f245c6a892090a96033445a8701122e3544904854b019a22d428b887113ea4d9450248b58d3e216650387071379152e34f86a51dda216445a8b4926ca152a42cc6a50d3e3bb428f88591309245e3518917252a1a7c4e149178d464dac48b537b8e02329294acd5124124d9434f86a31a3547c68f885c0930b4a544c253738dda4dcc05052958d4a1a7c4c493650e12261a6cfc5a9171d219695b846110c92ebe23091e892e725cc5d78b9b05fa31226a8d3710d3e3544957869f0d461a9494b80cf0515354637687dc963f0a2494a45158d4a1a7c3518b1f0d4214540df8d0d1b3e35427aec3191eb94de6375866915fa4dac33f8685231e028424684f4a6ef1a843518ed11b5a3b740228824a6eb1a843518824a6e715fc2ce53718d3e47129b7ca4d019a2862904c6ed0dde1a8c352925f10b527c628b851f13e11e7e032843887071dfc3cf8a0b24120e0a80dc31920354db61f78438a6d719fc342804f00a613ea58bca3b019e2c5a9b4c7071a6d4d9e14481f104314d9637686eb17c94d8e8158668a47b00f491e4c0b852e41da1cdc39b0a8a302a8c6c6a305ea499c8c680e8938b004c4e253618e1a26ca9afc1d30c5a173a9aec0a903312ba6574802aa057123c8154bd9953e320410f8bd8a6b71a841c984770c5a06e29acc66505054d5e2ab856302850576020815c8e4f12942d583a70b821104393535586c60a6c1964877894e21da8afc7130939207e11f871b0ef2207a8a6c62b0ba9452e2b384d097670c4c5d95111859607a24b1c96312ce0c144b050eba22217748674d2d8e0226fa688cd2d13f6141c6884fc38d1a3f0a874c6c103de16d401550e584e208d2843c1f50425405e2b284d2a0270e8c2e0500b8cf6138a7e2cfc121d2452c2ef915e9f833f0487285d921d53f062ee85db2299052e7e0814f02963f127e0cfc102a2421a0a6cfa92016053480b5009a012053480953539282227c0df88b6a6a3008c1e9534f805e01da502c70914094d360db822ca697121c2a491bca6933dfc29a8f78a68f121c8de4ff9805e0162197c0bb01dd042614d832e81fb042407e4f1b9ff203ec78d40fd8306044c07e8f3ca68b1e5439e5343816e03a29a0c0a9033d4cfe242839505994cf62ed920b0ece1ec43094b4d881e2d3299dc38f258d4ce63798670a41f03349074ae3a6722dd41858ae2a6730c141808b04a66f033c778533581c604aa5b3c04b16ce0782999c04b03c137fe19081d7259a0afc3798dfe9bd30c7c6f4532ba4020b02991c349058916d62da83f70bf10e7634b854f0aa60e749634761890e114a157c761055d4c8637a84cc9bff37fc3f951c780963cfa29cd1c70a712efe5df8c8505fa2d5a98ec4db23e94c26037826d01414ade1c583dea54302dc8ba4e37806238da91ec387081213041d44ea38ab248f2711cef11d46)) (q (ReplayFast.packedGroup 6 0x23e200bc10722e63a8400b885702c60cac083917311ba0c4c14f9095113e252c02a814d03ae254410d8bf9043e09e40ed888901e6220c03a8912829b0cac4a5816300aa2492083c01710ae041c70388dc820f005c195816300aa041c47c814d11e1041e195801702c601540838ec1029b025c42b8369004207ec04c807100de01b41908217029a073c1a287f30d7a09642c586551f8a09ec89e8535050a225a083c097002e215c1b4832b004207ec0b180551296230c1908359042e041c0e7889b043e2512195c0171d8a090e19086dc829b05343cd88bc829b0d1c1ac88ca820f01ac0378fd5005e01c403790fd1afa43ea079c5ad00d601bc1218fd70ede176496d401782c63b140799173029a0c941958017012e023c0cb836f003e115c036833306860d2c07a8107209d0d2e439835f10bd0d0e03690511d8e03d442a433380da401c0b990048657007c8b9814d064a115c0798055002e218c452808f00da065c43f80c71e3640120a6d17306861b7404b917306de0cac0798055013201bc010806d03f60864199814d051a195413d8345068e37e446f434786ba0d7c45d4345a12e1774845414da2e60cac02a8097004207ec10b81bd06660dbc07980990ca6053446d88c712ae22cc17e875c86671c1c4a6414d8bfe053445c88df12a6250c14c85ad0c6a074c19988a0829b01b431c8361213903ce0798325029a45cc1a1c8fb0656233404b836d013200842bb88bd0fe60d8c35d86bd04b207ec2c588e909fe23aa0a6c70701e60c94195814d11710cae04b806f00da38641b792cd068d0536192809706da45cc46f857711960d6417e817720d103ce07980179d3a026404b8023003e003c010818306ea03a48b98887002e1b7c8e082fb0d7609640fd86550b160cac1a2814d11d223ac47d834311e10d1604c858b11a2234c46f88d7068715d48ab414d829a0d641ae88ca829b025c01081fb00aa1c1c46588b912a6249c499894d070616b407dc4a7171d03ce0478197003e03ec079917308ad03ce02a8343021e03ca07dc01f012e0d0c0a6888b10fe45cc22b887b06de0d7c07d414d80d6007c036814d022e040c08a8ee5201e0c6c22b4343812e01ac036885510e645cc42f836f10c60d7c75340fb80d63a948088fff01f62152195c099012e01bc03686bb0d7a19541a190e721924384877908f0656176446b4343812e026432a8343129a24ac2ba8922868701c4037806d04f63f041a1909102ee417a1a1c06d0bb2186c846853512590a16469821f125909ee13d85db0bb2431213dd1090bba432a0b1c93702c5076e8b9894b12a2026404b808f00d601bc036864f052625540ed862d26be09ec0e986070c6a22dc46e82610baa241c37a8353077a0f041ce8889123a24c40678133201909ee037806d054e0d120b1c1630132025c13d8343050a082c10292c106950a162d7935f110e0a121a5c6510bed0a1604b808f05264b0410481d7050a232445b88f91276256a1a1c34b1d56058c13d83430132025c32a86630d024e221a5c163011e025c1a5827b052618941a1806f00da221c44783470d1e1a6433e434b82c609ec1a1809700de01b49af828d0d320d141b486630f0623c21a1c06f00da0d0c0ed935f041e1a64345834506950d0e04b802103f601bc105820f068637fc42b88c912a2227c46e894b0aee3aac10f88f906b243ac83182cf21850d0e04b808f052618942e786990d160d0c1a5c7f3012e0da401081fb119223e445b88dd12960bf41ac90ea8687025c037806d06de0d1a13dc88702c601b413d8861119223e444783430aee23741ac8f3902ee3cba1a1c8f9119201ac037806d10ae0d0c1a5885b116e1bcc44f82fd1bda07fc7a88f0f04763d5a447c663129521860b1827b10c20a1433188f090c3058c13d8099012e0a1432a86630f0618943354663812e026432a802103f64e3c46286628f07025c04c8655128e253446189450c6e0d7c7b642858132025c93e82850c4a1942340cf13118a2514331c5dd1e610a162d786bb0bf237b40ff87f284f73b14331827b0e0e232c340828511411a061ac895300d601bc10f91671faa43c43cb823f0f06429c50581d7117109ee14286630d02223c448862511b609ec34088bb0aee01ac0378dff11460bf447a8325041a0dd443088d101b64164830823d1f6923d604b80210fe6419c35d81fa91231a0445d8097004237fc45182fd121a1fcc46f86bb06be07ec87588d68cc71a0433188cc8d0301bc036834706861a3c34c86f30fe608342e7466391e622f41428891043e1a0431288f50f3601bc33190f08d0323cc448821f0d0224361068e008d0323cc04c809700de1fcc47d86bb06c61a04478428580d601bc77a4163850a24dc0b18ec4910f025c1b748858d1e492242dc5f700de01b41a3924b1fdd058e36f8163271649a22aacf950b7e3e8212cc07100da1a3412c8fde82c70264038806d23821a3435e81631c72132e2c482598aae154a0b1c01f23821af4077809700421aec0fd864b00da01bc347836f068e1a34038806b0aaa1b7c107820d064a0c8412c81630e3a132c7e2890d10b6110449485ff125d216e49f85ff129d132e04b802103f601c4037892b11ae230c48789451dae226a0b1c00f011e01a4038868d00da155403780970d1e0dbc1a386bb0c9601ac48893410996) (q (ReplayFast.packedGroup 6 0x3eb47cb8faf0bb63e8441a8fa90842206c105820d1f363e74117c6d30c2e205c4d0911103ce08bc7cf48359f423eb47cb85db0cb63e6c107820b1f3a3e542aa920b0ece1ec47d484210da6185240dcf950aaa4cf23b1c1a71f5a005c054804d01e2046c0908f8f1f3a0b3c0f280a10ec609dc3b28f9f06e60c423fdc2071f3a3eb43fd88f51f451fee02680a9002e09cc0508fa7091a3ebc32c848b1f5608143378fa90da6109c2c7849d0fa61fec30c881b0b76175c1008555071a10c402283d507fe3bbc65741eb815601341058f951f5a068c00b883503d649c43b3848d1f4e1ec47d78659103524ee202842507fa0e347d04937891a02a4026806f24ad20d600b85dd0bb63e8c41a8fae926b05c40b989339f1e0ba47cf492f81724982496cddf00b524ae056892982e23e4a493d22f0b1120ae11c882b0441236e0bf817b02ea3e3c7c88f931a7e236c78648d384e636f46dd8025017a234c34e8f370d8207ea469c0b1004e009406b806d09aa09cc02885e703f60b2416e8f9d124e03748cf872f11a637848ea8a8a91a701b424683fd0142101403288d2924f3e3c0828fa88f9f10b439487cf00ba04547c98e630b1e23c2492c4ef1f55248e08a805c8997132c2c54911809a02ac050425784ae391a487c5dd1f59236e468803300b61ca422486131f5e123c2448fab1f4a236c95b490d806635f247dcfad11eb3e9c7d488eb91d63e841c388f491d7005c054804d11ea0e2c7d288fb11d6122448685dd1f2e09d4050490d8152234402683e509aa136c26b8f8f1f56046c9a18a8b1f22241e0bc8f9e91f723d41c58fa511a20f6c7d787750bb23e6c1078f9d0da623ec1f284d509b6135c7c78fab023603b4074836922e6081405d84cd0bee344247dc7751f36083c7ce86590bb21ed43b8881a91eb234447a8faf0eea176471d86591f361ed4107877110363e7247ac0a911a223ac1f083df0bba135426d84d71f2e3e3c7d582750236123c8c948eb802e02a402687b523ee23ac91387d30f6a47dc468809f091e3eac26b858f11e23e6c1078f9d04163e541028f970bba462c0d18a73103b20747cf48f18cca1272475c0a104e209d47cc8f97034e237e2ee81e6850308e414048db89ae3ea21cdc487073523663ba8fac8a7b104c932426f802e3eb211ac5492359063e2ed920d0ece1e740c7861b023a3e92117c65b0342002400081a71f3209bc1178235046e0cec1408f910ef2489c38b8e3b00b63e8c786853d0c7b05ec7d5453d80a6122c72680a907cf05bc7c9418f8cb6176c31e83e7034e3e64137818f103a07a21f3c65b0bb6079c3b3871b0f621de430b870d0505063e3b387b10e02185a08ec5db1f4e1dd47d18053090a0e548d6818f1f3e04747268f99241a1d9c3d283e708ba11520c7c18102f23eac2a48f90823b3e9c3ba8fa3072a121402982790cb6176c00b81e31b7a36ec0c78f9102de05dc0bd8f931f1e3eac27785450a7a4cfc08e80e901da00441648d0703d21d9c1ce87a508ba0f9a08ec0a9023a08620c7c5db03c615247d5817f02ea3e3c7c980b7031e3a5c7cc920d0ece1e943ce849d0ae6190a0c7c0a90126005c0c792210431235e22e929e91a70174786482d893a163c7d447758eea38d432f85d90822234c3e9882d093a1c1432148d38cbe176420887fb0e1a185a3bac5d90822197c3bc87750efa489c3dd87a51c760f9432183e7093a0e141c5857108ba3e949638faa8c273e6c32f841324ca3e5c7d688d303fe3e7446b877b050208dc14191b90c263e7a46bc7b50e6248c471d4613a4ca3e5c1398f9d035217643b886130c2e16ec18788e706da3e8423e933291a73e6c7d685d90826197c7ca803300b61cc439987710f4a185c385849c91a3103c7d448cb9f5210547d648c7882e3ea2462c8311f5d230e32c8fa6917b197c5b7805c917722ec7ba8413228922ee203840d1f0d148e29189c7161a149c29089d49173018421d486390c622e41868309186d22e6582830f165922ce3859360914b18a41469384912f225c53f8a8906c62a9a44bca7d150e0d6454745938c9e164c4df48918c9a086a327c64f1339223e5b892f29117222c11e82391f69222e7d8823b20b1221e58b8c4890ff181c4ee487b90f621fc50680cd141121fe06380c914dd21ee4b8895d019e25aa0a6c4a7029921ce2b4847890c7273c4c1830b13552186736903890bf217c82184631f4d217e232845f1f4920fe41f878290b7165c207849c9027012c1eb479b88be1e0c30d87d10f7a111a3c1c45f09351dbe0ed82608ed310a424e8e8f00b11d763ae85db0bba3baa3aece7b0bb239aa340c769093519f602493748cc74dac208842b1b49194e1c783d48a7f14fc903464f931a263a303c9691bfa286a2a8c4c10812270227fcb9d17e20d6462544c597e62e8c1ac8c5a88db2c943838b0282271c1c4d440fda1620b0a07bc1131e7a03f478e80f71e550e0e20e914e86d311b429e9346869718cc80e434783ea08621a2c3510ace497a1a1c3151b990cce04c80970ca90cae251850509890a1610f807100d601bc03680751fb23ef4220813311b109ee0eb92c084b30f047098e1a83b7003c0108162802f3aa400b4163851a07820a6c44125ea14da083c6e1013201c40368550802f005c04c802310263b12079c62f22ed005e083801722e6) (ReplayFast.packedGroup 6 0x7b412b843a86c3480c7ca81ff1f3a045c02e42d19342112490d80091c7509fe00c87170e3601743a380f1178639a206cc01901d213bc16840c180a24c247cc87310ef61ca43dd8017014248ec13a82731f363ebc7cf865b102e0d8432040199f4e03047c7892901b23e8c00c8f9711a2048478680dd921e45f200cc01901823e3c05fc2730bd100662b88fab01ba3e4405f80c11f1e006400f827f1f5e123c050817d1f3e234c6a4813f06d909fe7d380c11f1e05c47c9827f1e1a03647d18019003e184c0fe893f243909fe06c827f1f450f867cc833b1151037606081771f1d03660608f8f1b7a36ec1f080d91f2e03740c7c1771f21037605e80bf0bcd036641a8f0d07c2175c06e82c901823e3c1698f9f02ee03647c883711f3248344d08729031e01721f0cfa7004e0f841fe80c11f1e006400f88351e1a39a40b8817d1f263e7c93888c71f3523ae01a883f09363e9422e91a2918f3c342028fad00ba199439887330ef61e948af9358906b03047c7879d824224a23a5c33b1f310f8606083e11f1d18f631e8f8e81bb03047c780dd07c3122c0bf8faa81bb3e9c1f085711f56240c786802707c20fec7d480c101ba467c73484290e5e01722b8c0c1099705fc7c743e181821014265919f0e5e0f847868e6900b90f86265874b0f4a101409084311f263e9c7d08fa90b2e25141f085711f351d1e02d800103c9132e20280c11f1e009c6de8dbb0e8e3e7c0bf817102ee3eac7c98f91024202f405f8f0d09963e5c06e82cd0f3a1794731811d823a3eba06ec0c11f1e02c426a8e6901b91e762b88f9b004e36f46dd82cd0bae17940f48faf0ece197c3d28926899709cc2654747818208ba31ec8eb106915c60608f8f0ae209a42f4c17d1f3d15c60608f8f0032007c49580a08997007c00c80a101823e3c05880271b7a36ec0bf817102ee3eac7c98f910242302405e8f0d0bce0b341fe84d5080a39a43a3805c87cf0b4c0f2418f8ff63eb2060c0c1013e024c05b8f910032007c0bd816f02f23eac7c98f9f151604841398faf1e1a3e5c08e8fa3118e499208ec18f1f59030605b8f91004e007c1f38f970f3a17a47d780c11f4a241c7d184cb1f2615c47cd817b1f5613bc1fd8405023a3eb2265c0b702de3e42060c0b71f2202e44838fa30996030431e44cb887a1e7405b8f91017605ec2658faa920f17a47d783e71f2e177c48345e98f3a17a47cf80bb017236f46dd92fd0bae17947d18907803e00643ce80a107ce3e5c05b8f9102de3e4c0908e6311a245f4786479d87ce3e5c05b8f9102f605bc7d58f93091e122c0908faf1f463e9c78685df11a245f22f4c0b702f23e421f3c0b71f220f9c174890687cf02ec05c80251b7a36ec0fd83e71f46179e2f485f10d390f9e6dd8dbd017602e401281fb0bce3ebc05b8f9107b6251c1f38f0d02f63eac2438fa51f4e1e7430943e782420f9a4a3cdbb1b7a02ec05c802503f6179c7d789471e1a09fc7d349479b7636f405d80b9004a07ec2f38faf016e3e4400f8019014205bc7c98e63243a184a486c8c700b91e767d181fb03fa175c4a08f951e1a24347d645ed86763e422f3c5e70bd916de0788fa91cd2045c7ce82df1d0e03b22b9c5db03ce1d9c3d2879d0ae5006e2db8633005200946de8dbb00363e3c077919d07f21b041f981b319a1006e010801b02fe05c40be8fab1f263e7c245927087c31edc7d08405128e3e8c42d838723ea195c32f83e109ae3ebc2eb8fab158225360b98f9e929723c47d64947880a165c7d6866511ae127a4a2c85f093115567d38fa91f2e3e8c0d1921b0ece1e940908f930aaa216a4a1c11500b1250610285f6927f3eb41278f9492073eb44818395071a3e841c2847b10be3e9c20e81211f263ea42cb8c9709321f4c3d3922b1f2a082c7cd8665193624de40d85a4920704847c9848b07f613bc0b88f8e91d704844758f9291f710a47d448f5802a01a2475c0ff1f51230e2038afa906b39a4786481b8de219c240bc65b0505063e02980170142393413982691f323e5c7cd818f0ff710ac7d345738916190c7d58fa7085615cc24e47b1891a0b323bbc4190bba240a330c1fd1f2915c60568b6c849f00cc215805b0e661e9439487bb0892093c7d786590bb2127452f8f051f4a121c7d585710c85093e019842b00b61ccc3d2848f1f56198412747638712111a2aac6591f5909fe10288d91f35048609088fb1f450486090827f040a3e6a13fc0a91f5a005c09085550ec63ebc3fd8f9f0cb61ddc103827f06e63e723bbc48b05a306047d5427f824208047ca87fb1f3e3eb400b80a9009a028498481f11f3234fc11c81a51f2209fc16889a28ec709d4776455582421fec165cf9f045f05f47c741219f523e9c090822f1f5a005c054804d11d63e8c24689371f3202841178f971f5a09dc1358f9f1f3619942aa820d1f3a0b2c8dc91a723d515560d38fa11f2a155401f823905021ddc0e141eb84d62442090c22f1f2e3eb440d811b0242019c7c78f9d059e1b4c7d388eb084e3e8c2468937071a3e648f18df10ec61b747cd8b8b03d6456a117cfad1f5208bc2138fa6845f3eb440b8fa9103604847ce86d31f2e3ebc2ed822f1f2a482c3b387b11186185a40dcfa9008a3eb4054806908623e9c4758fa2845f3ea47d68f971f5e176c105820d1f363e7432d822e902f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c34001842d1f59000e00d80031f4613bc7d58fa9023e3c347cd80af1f2e09fc3e98fa70b1e252a001c0af1f2e006c26a80030e5211244d088cb121e079c00483e28007047c78680190006115c078890c8007047c78680af1f2e006c26a80010122023c00c8dbd1b760b2436280031f5613a47d484172406016c02e8f95006a06c48cc82571f41000e08f8f0d000205d47c98e6311a2069c3a3800317f61d9a057c0c11f46047c78680af00023eb420c80d905ba3ea206cc01903ea115a060c11f1e1a0064057845705ce006c3628001012a36f46dd84eb07323ea42f383fd080a1902057cf9b00360004049811f1e1a36f46dd80e3015e3e8c27584f309de3ea40d98fab03f639642eb8faf1f5a1f3c32d87bb0c861bfc1b78f9e815f03c408f8f0d015e1ca448640af8002047c00c80c105c202ba060c4490036038c26a80c11f56047c000809301b2175c44840d98892000408f8f0d07ca104c73187168183006c26a80010126047c00c8dbd1b7613a42788c030366398c46881fb0bae0f9200dcfa7003203bc0748001023e006c7cd80ad1f2604b416f894c8037047c7868fa90852006407480f10002025413c80af032a017439987a51296163c1884001823e3c3400d80dd1f463e9c000848b091a3eac7d780c11f5210a42c788bc818303747d1800109163eac0c08f9f023e16dc786400181ba3e8c08f8f0d00023e3c0be8f9f02ee3e44036805302fe04747d5400182423e9c06e8fa300a603047cb811f1e1a006407780e9059203c41178729134247ac0f281e91f3200042eb806f267e213c0508fa51f4209c406c8fae845f04847d380dd1f46047c78681f700ba3e842028221871a0fea090c1211f3e03747d18053023e3c341108f8f02ee05fc7c88fab00da0476545811c84433e9c06e8fa301823e5c00d811f1e1a13bc7d48fab0852163c13f87d31295048606e8fa302fa060409041f7806a107c02d41b1823e3c3400c80f1022e115c16d8f9c81bb3e9c0608f97023e3c3420980dc8183006c13c811f1e1a06c413a8faf1f4e03043098fa2818308840d8801b1f4e09cc7cf826d1f32047c7868fad085607dc0f98f951c120302110c1b104ea3ebc00d8fa704e63e7c08f8f0d003223647d181811f5602fc1f981f901de08ba0fbc0330472069402d87290e621d3c3bd822106b609f2060c1a9023e3c340d8826d1f3209d47d7809f012e014400c8fa50c3603046ab8fa1009600ac1c68fa3083217640f98cbc83633e9c028801b04f23eb400b80a103ee06c47d187751f5e17ac247876483ef3eb400c81f71f46122c1fc8fab03ea03bc26541f78bae047c786842b003619943ba8faf091e12247d58fa51e0a489c3db87d30e6623c45fe805d0b1a3e4c078819e8037006c7cd41a78826016a00dc01b1f59036620f885f107e0e2402d86350e521e84223404f8852163c5b7805a8037047c78680170036175c137801b002e176c2ee8faf1f4600b6135825c8037047c786801b009e01440298f8f1f2e3e8c20c802d01b2230416982cf1f3e3e741048f950066016c39482d11189036600d811f1e1a014c7d18419005a01447cb82c922e6252406c8f9504123e743698fa8805b047c786801b00a63e8c20c80511f2e013c442802d05921b0c17a82091f2a03664388033125900b600d8921009e0b2a00dc3771f5e005c08f8f0d0676006c7cb85f7034e48b40508f9904d248347cf89a10e52036408f87fb1e19006e19d83771f5e005c91d801b1f46093c330401b8032122c1fa8fab06c200b48cd81f700350d8608f8f0d0bd23e9a19dc017023e3c3419d826f9f2e0d840fe8f95049e3e8c1378fa6849f047c786824f1f4d0cee1bb8faf002e047c78681a7245a02847cc8269241a3e7c4d0872906760df47d1433b823e3c3449d811f1e1a036602e80f101b239a20d3c11f1e1a0df47d1848b1f4e3eac32c857302f606040d38f911f3e3e6419d8e9103463e521bec41922f90dde00b811f1e1a09ac7d380a1091a12242478fa31f4a3eac78287b523ee35f40198f9503fa3e5c08f8f0d030220743bb4121924a3e3a08fcfad002e047c7cd8377122204847c9837d1f5e123c141437d9f5a005c08f8f9b06ee2444102820b1f2a04847c981751f56122c2aa4377823e3e6c0908f9304d2253208fc11f1f4d0a0e0ba8faa823f3eb4332879d1f1e205c08f877d0f4a3ea421388f0823f04847c9801905060ddc1be8f9f1f3a047c6b741eb891207aa40bc1211f26165c7d4471782ea3e4a2f5c2791f5e123c7d581a91f2a1c5c46d41b19f36199424684851f5e3e9440b81a903623e542f58f98902f122c3b2cfab03f61c5e0bf8181126509be05f8fab03fa3e54019826f091a3ebc7d685e98856196402d87330f4a20b205fc48b017e09be1378360817f3ea4214848b00a23e6c2f482cd09de3e3c05f81771f2201b4050864185ba3eb22f4c38d1f4200d41ca8fa51f5210a441f85718cca3eb21b0c2e924750c462c48faa85d302b402a801905d2080c4958c031f1d0ba605689351f250b761b08f9b05d23e74394874f00320b747cf83111f1e0b840b98f9286231ca43a785e905bb024c0ff8f9505ba07ec36b81a110563e62174cf9b06c21cbc3b280550126024404780191b7a36ec17d81170da62244164831106e63e7c17482eb05c604a43f989c90436) (ReplayFast.packedGroup 6 0x4322a3c3a719d207fa29fc5470a7e1332438c68f0d3217d2435c47f243e11e21b0c4a702660d8241fc6f50de62f9241ad3470b3920be24491bc905b180c2d49012905745644d6481d801e4d4240cc28d07b11fee95187fa902f1bd48e847fb86ea3a0a3fac60710fe293c0638b3a8f9f0d4c5aa477792fa1ddc18489a48f77228c18588dc8f6b4bec6c245398266129429c81088c47014c21c862283a3071c0e8802a8f3b065c2d2477d8952386a3bdc37518191dde4be8afe8eeb1dd49b780c9018e2ce23bac9db12ce033c4c4476586ea47123b1cdc116011d466ac85191a311d364af874d14320c3c509474d92be0c341848a3a8e9715ec38e40ef95c62cb461b82fd172902e605c80ee8e8f1a6434786950d3606dc45490e50be91d060a085528e2f129c2ba84de8dff1ab43538ba288a311449c3463d804a18f2369c563263d01f62dd807c8cc3117c3b145938d06164a0f5c07103d519763138bf680b700bc02d464f82364d022dac6c10b69193626b91f48c3b1b1c30e46438abe134a320c2ab24cd18f60088e548c6f0a84563462d802220ba30fc6e1230118763538da68c2f46c46134397871a0e5c26846138db211fa302c0a51b15007600e8ba9168117b605292128bd7009c22b45e984764d3a2f3c34d06a64c422dbc54923290926312864707e2092208fc11f1176105c20784091ee5047e08f85b70846106c7bd45b7a27e10a47b7411f823e45022c9c68b0d321a4413843658ac20d92275c5a90c0214142754573878e22fc34b914a89d713ac8da45718876213c21c455585363b7a2a5c475258d14f62758c6e8a130cbc26644f1a662408a276c6a31c3913ae3fa87de89d30e7c81144cb874e128c0649098823f047c8a743fd87fa2c545af830515e10ff61fe8b8506162f221fec2fd0602323a1fbc3f71aea18ec6bd43f78c6e18e46b8409b813619721f1cd791b0218d46bf43e19032115a1dacc4b019e28f21d6d3630ce10df628489d3194227542888cf685c70b8c4458fb285b3036c16c411981b6046215bc2b724d90d66099818706b2476c3a8810886ef4b3415f43618882220430e435b853620e219fc03b07524d1403c433b837e20143c0854b0b8502fe05f85f4862b031c0668a2a86230ef48a642eb8cea42a40728e7485d33dcc2308f7085cf3edc83942e380e6222c82b823f20c10b861cc83fa85bb024c0cb4229804a00a494c822907a90b6e59082d396360e9c58e42d1814a022a165c0cf1b0d0a0e2df805910d60eb2140cacf034d09fe1d392f084fb15fc2d140fd863e157c266869b095a12bc07e42758c3e3adc196427392164bf419f4119818e0bfc08c874d1de109c61cc83fe84231b040fa91dd22b6038c992869b0d2a1a1c34c84f909f6479424583f70142341c134805f03620842137cb6b16f109b6575826c84bb12248e74019803241fc12e860f0c12357a12ed07f04ba35a2136c8a7169109762dd907f0769093e313916e847312a42568a00845f41ac8188db3078a49ea0ffc3a70b8107a614f831505e507961a9816683670fcc0fa85f68363010c09441a9853e0c548b6418f869e073c5d9412d825a03240668a16825b292c0638b3680a301c402882752519048603884870141024672b809102423ff40878f2c8243040c07c8f1e823f22ec20f8f7c823b1a9481641158776405a088c31f218d04361a882c481bb1d0c06940d9843e4d52060c12f1b4102fe34c868b05e102be31681d31bd902460868105022e044202bc04d2375006e327859306be0d8c4cf40198c0a32dc65a8cc680070a8499140018036000c7c7892901ba1cc43bd87290892000c7c781771f22030402b8f9701b23e6c0008e63022a0b8c17580bf1f4600647ca83e100020a0432b865f1c7a3eba00cc00100063e3c048808f003236f46dd80af1f424c747d440bf8002398c0018f8f02fe3eac0bb8f91023e3c346de8dbb017e30242f341158002398c06e87310ee21ca43a780031f1e05dc7c880c100ae3e5c06c8f9b0126047c78683711f3204547ca81ff0c9a3e742eb8fad0cca10ac3678616822b06944154057822a3e540d180010126030402b872913420794164874f01b23e6c4158f9900063e3c1b8818e80af04547ca811f1e1a00cc0018e6900ad0456001811f1e1a39a406c8f9b0182000c7c780010126047c786817702e23e447c98e6301ba1ca439989a10f4a04547d1853d1f5e20c4164836d23d61d2a08ac00100063e3c0b88f931cc605fc7d581771f220254048808f023e3c3400c8dbd1b76302408a811d1f4215c4475411d80960e3401581a12332079c27685d7109d045600080031f1e05c47c98e63023e23ec78640dd8002000c7c781711f26398c08f8f0d11f6017206cc0031f1e24ac00040c180060b2a057c1a904ad006e31e80038002047c7868003015a3e4c00d81151f51006e06c8f97015e268406082c923d63e64000800301ba006c36280ad1f26047c7868bbb1f2a0824928816f0bd9037606c8f97015e268406082c923d63e640018e910e823e5206cc0010006047c1748f0c818303640608f9681b3000400180ad1f26006c06c8fa309de0a0a06cc0af08923e9c00d84d5023e3c34209890f07c9030600c84570002047c00180ad040604b2057c7290002000c0568f931f4e047c7868fa90852248a001cfa9023e)) (q (ReplayFast.packedGroup 6 0x1c043868b2b0c0e312a5b7d2e52579039631284b501ca19d42bf88ec95832b044274b5f852209240504b5586a234ca595c00115af1c348108de6876f0edc09b929b0c4a19a4278898d8abe17ce247859c89e3189400b867105222bf405043b7826e206494d81370d8e003459586c3204616bc0fa84f1076e42e496086250ce21914811804b0d8a16bc2f986a1002e2b5c4c68d8911452d4e59d830b18952d2600b83c5139217320fcc6c30c9207e42fa4b378f6219a259ac6c516a52b5e31288bf15ae173a596d2c700fd2cae380870d16551ed62d887b49657321c3048c2490972fac313884b1145255e37189569643424c0ae808b011a10dc5f380150f6104de09b8b1d8e1a246a58dd09302ba10ea58bc6e3124d213e59f8dc3109e122c24690b6826f1c3430081370e02321a586cbeb0c4e32cc4514b0197d616f4425c63310952bfe8df91f895f7155c37b4af1891a2cfa2f9c64707f217ca574c2df05e92b6632385f286cf0d9c0504acf85e20bd41b38b6c947b110461442df853e0b7c160493b8c4e228a1e4c565099a15944ac83c909a5206e8d5879f9036167218cc017061b189c0d9c71d075a472209bc30d1cfa04dc0fa83f303660c6432480170f3e028209bc137061b1c343808ace826f39f4363893b252e39f40fa8319253604dc363870d061a2ba4227430d8e1a2b6417d8e7d2536447c0fa8319026e0c345748701189626fc62d8c7f154e28f41da81bf20a6248a186c70d1cfa4a6c88f81f5063204dc0a9801712ca42f43808c4b137e316c63f830d00fa2f82575c56312ca1692574d09b15c737ec2c54ad99cfa07d418c81531f9e1b0c00b8ad908b60d1a56ece7f25092b660308065130e4baa18cc64707e217da09bc153002e0c6409b8067167e0d1c1f8829112d62db4095493b83ea1b0c14f8313127621c41784acf984a183c63f41dd89560772446c05f042d21c60a9836c826f0c640fa86c3002e04dc4468871091a1924050845b00c60d1a108c31904210c3614c830d17592b1e247826b01412b1699f84369583038c18c8067266a065456081f105de4c948f782189583005c0508a8f87de2cfa545c04b042902fe361826904d602fa426c2ab1589077635186e103ba213249dc6e503aa063c1a486a5054e1b8c00b86c303ea0bd4316893b13aa0e649974a8996a20c2c63f4a5d8e02297253ec64125fd29ce24580a0868707541a144d18de21342537ca2b0ff1048e152812289f315ec27c41238322351c7c5824f02ba048a515c7011455292e3148353257528ae3868c24823b158408e4a1b8ac606440b391ed024d06de0db82328c4316ac3cb87990ffe112c3f885c524aa118c3104a19843e3c0243fc34510fe490250bc95909992426484930d1845283e10f8d98927b02540cb42e985d224f422f84651e2928362b3810d22e24904025917a928b0d4c4a24a09842e084c02280ab00d108e634b82389403159c3ee48c5814e022a08cc1870231013602688c489f7013427d44b9809a12e225bc04d096d12ce02684b290ff013443f41d1809a074241fc04d107d0eb602683ac88b7013422d40fd809a03f2090c04d024108a6026822893ab013473742eb809a0baa108c04d0421095e026825693a701348e349cf809a4dca4e4c04d1b65271e02690e8934701349b24995809a4caa4c9c04d205508be026822e9323013479f498d809a4c4a4c4c04d2401261e0268e0a9307013485842ad809a0ab21e2c04d078925f6026921c92f70134726496b809a49c2147c04d051d25a60268d9092cb01346d5495f809a2a2a4aec04d231d073602681cc81430134050402b809a00aa4acc04d22d1249e352892692af3e2c03e49559db60c24829411d8c5e04724a9c1bf1ab5253e25186b50b523efa0dac1b51159253614d8fbe92970b7c07645fd99ba17f24a4ce790e1a1c2c60c494790d6251c04248338ac2189c38e85a513d20294419886b128f00548ca49458c5e020c130493f9946256465c400b8342002a49dc04d15b124be1d38c1289e7189c8c242cd89e61b0c1664909921227241818b8a92130c14187899091ef24bc07442e985d23c42086c8f70219188e28f80c90a8d14f61d285a90a79014e34d9240809b3e04029804d0c4610e448446238e0e188a49ac39f063924ce0668dea925b0d448a5869b058124ae26d90d8925318a408e4623809a188a493c349049d0cf634e833d269924968e0868b0ba1248e064832a85b70b6c59a83a1165524863808a0e921f4814061490d87aa0f443158dec8707102c1c1490ba292455420391608a8b15142439302920f215c1b644fb8d8a13ec6c286930d3612ca37fc6ab0dfd240e4df8c4b187231fc6468a3d019238aa259c4b315d123ee314866a91d7129c61e44b98dc21a7425bc4b9096d07960c8856303c912de25b802a85cf3edc1738fb908ca41ea46dc701110d23663838d3491a7197c24e48d18aae25ea396c72d23e60bc2465c50515b9231e2448454918b01bc92c48c18346237a2b7cc99199a0e94671456d8ade15b465547b58f6a462245ec04507ad13e625884f8917704b44b280cf130d22a645488bb133614144ca48bb8a0e147c5d048a993262e642898b9a914f0d3c0e782c687ef1bc43ee43e387ee0f8a451c561111719c423f80a710d522061898e2c90ff1a6c25684af2162) (ReplayFast.packedGroup 6 0x4de1e0843b026e08348904963935e2c2417f8a2c8daf2c0436b422b92b208ac0dd42318d8e08c44b14b71908244145c749ed98622c5c32e8bd913d924b6314828d0d46157c22c836b173219b22b9c57316e11ed62d787b48247459409140bf84ce02fa38bc6b10e2d1d1e3438746845300841144345868a24b2086c34502190bfe17f8ef2977f09a48bf463d804e18f205cc2e501710a0e019828280af011402b428188260a02114c01304512e9e99684cc973f02949ad49c7938e2efa5bec10f1c6d2d86622920f13712b664a28ba718c52a4e3808ad693530b7c493c6c7064e185c0ab912090ff210c3e188408a4f149c28f851b1351149e4d6852718251f0e2d584a324322df216fc2df0dff447c73e42df85be1b1c0eb92c11d050b7e37f8e7d053e1b0c18981f505e20bd416f88708dff1bfc73e929b0f8621fc0d98a2b02ae0f3c363828b163a146c744487f80ce10ec59f83ed10fe0f5c0d9c627110606ca43fc31f001e075441f82c6895f1a6c25784ad13060b0a37fce7d253621fc37f86e3124e2e7c94d8e7d0dfe1b8c493887f02ae2a4c56c8a2a8dff21fc73e929b17e22e7c5f586330dfe1b1c386870105162c741988a1918b616f45f084a30b564c1414d8b60973f055c3638b9f0e021c341458b1d0662316c61c84a325c12fc65498bf117d6220c5fbd26f0c8e116a5f8ca2b02ae2b66363870d0e020a2c58e8a19137e30e428d86ad060e17f2549c3f3086610e456c80650c4e220c4ae871c93cf1c040ab89e70dfe1b1c515870d163a0cc461c89bf0b562fc488a49e78e0228ac293850f13cd21fe94d8eef10fd291e5238a9290ff21fc4cc4bf1860e40d25f2c84b187126662af90bd1bf6167449e858a861f0c3c182830713750c3e5c2830f1331241e04b890685bf0d2416f49df81b6402c76f48eb91d630ea4cac31f13290cae628832b18810f160338dc318560f5a151c69905460a941e289de84a7094c7134bd181d612bc9204bc9863e11f24f1c34917b9160628284a30b01232e4658cfb0a3e278a56cc2b3258a1b041f98ad911792f1e0978154978741a40818f5a973f1b1c59ac70d089d055e36381571d052be61e092bc91f70a3447d4aed8786134a575cf8b23892b661c88466914b10e421d83ed07ad1b5e1468629069e229436b81cf1669055e88f81569123224410c4a7186ae2c2457c8a7121462b9a355c20b0875073635486aa82af055c0e68ad90c4a4a6c2b185f38cd217cc47641cd839a055c94d8ad90c4a19a4476848d167e475424781970b452b660ab87010e1a2c743008c8694cb47545f34a1da67e36ba4e3c9c706020c1458849c797020c2c5764903896238542a68d3d253e13da0abc1cd02ae005c481929a925b0d4449682c107860ec44c445bda4e62a9a1dbc5bd03aa0eda481c15315d6191c1f8866f128210e2367c69b054a119a2dec351058d0ede1a8899482af0edc13d815684630c1c1878a1c82af1b1c957870d25360edc0e686c704621b8c23e8927063e1f0c4e3844f0e0226fc8108c3918fe0d241508c4b120603241d381bd0992288c3f190b30eae055a118c6cd039a4a6c0a98231076e0394367870117c231fc5c48aa7191a0a6c2d5821f14ca2b642de8b1b20423f6a56cc9bf01ca2e243568c4b21ea271c62d892309463c1a4e3c01707e64b14774929d0632081c15989c694cb0c7c87a4a5d9fc243ca523cbd101b230ca511c2a30589248600a8084876f49dc0e683b7258206f4811839f22161b1c5cf83010d9a0b2e165828a876f0edc36391c50f8737ec84d92411dde162c8ef868d0d2e2b620d8c1b103c10ede261927717860edc49080e51446297414b83010e02291c3e18a6492432f0c52e81bf1241288e3808a2297872f0c18083b7178e1b34067870d0e02361c63f83a718712f1e0678301266e1e1c3f0832b039a1b3414b83010e0236fc1cf85bf1dd234aa5e1c3b71786039436680cf0e022ee45e38e2b172d2f0e0728701150e06fc5dc43b7839a16f41db4bb3952a06fc62043b78d8e0a2c36392af173e1b1c94b8301052e4cdc06787870fc20cac1db839f0d9a36fa1dbc1cd076e375c21b83f317631c344c24b9f81ca286638684838e022e221dbc62708f6120c2ad83b68b7b0eec2de8e11076d098e14d8a18842b0d3c31488a5039e0a3436b8263042a084c18f91e68d571aac3568b9e97530c1418389b6974715ec84d4b718c4a0f1c93791850c8a4af22b7c3a10add07365158b710c1232fa086c5672632043426684af0399055e097815696e328ac5b88e7c973324a44528ecf01852dc65b886250cd2191c2784b8b860a0c1c4da42cba52e0b2c9574123863e1a945d883510d2a048a5a7c301169d2dc63078b1c969f0c145874905920a2d3a4eac9d50be92dbe32383f90bed2d7e49e85a282db05740b64b35a5520852595c06508752b062d791d9071a42e24f8c29107b112d625a8b348c0f169c940452593e2341429289d881cb039473e45d183b2072c01544d192b249021dbd1ad086504de2e885d50d2e1342072d11f026e189494d83b715fa19a4338801716be2b0407281d711022ecc47686f50373123c49e85a081cb04dc312929b076e19c41488669002e08bc0138afd16be03943d88b6f077a06e456082590d421b3c303931b0e1a1c046258b1918b626fc8fd8be08c0f))) (q (q (ReplayFast.packedGroup 6 0x14dc14d851311de03f229bc2fb0e76233407e432b963a1ab42af84d30e020e7c0ab86c71d92200c3ed91c3108e1b546a28dfb022a157c26684a1213615ac606832b147a14da195cc0d10ee30e217fc10d02ae1b1c2a082ff06022d3c4b98b09078e128c2828d4f16060c3e1cf8dc285ff150418a82ff161e28cc6208593019e1e1c3f0832a85ff055c2a086c7061e0bfc94b85ab052e41dc2c08bb2861f1c2436392970b560c3c2c0911f18ad164e5878a33266e31022a0d29b0abe1ab40ab86c72482134c250839f0a82144c58e4541852e4a5a289c5ab23e113966f481d70d324c52088c0670221138e04a85708993270c94393372505120e1de8dc287d74cdc51643c78a1e31aa1c3c0d1094646d43038838864f1b542829382862b043466c929a861f447c62342cf89564bb4751410d8e1a34b4167870d1a5a1c3408685130e024a6c7778c5a860f1c043639297163a2ca455342ff96122a5c5948c50859f043428f84c2858b447c74142a39ad60c544d642818dc2155c49442638c4a220c118c8a324de2fac57e829109120282086c70d021a120a098c387050104361bd8e7d0e1a04c4493810d03ae4af41cf82df103208c40ab82630e02379c586902121263fda131c6ad0d8e270c94388b301920c1c39284c8846320640eb85b31b9202340ab82158e022b5c7fb41cd917604b44ec41318d8e3a0c086862512ee249a086ce7d163a04c437f810d02ae1c340e641df94ca1e720e6c6ad039a16ac36a85fd1086208494d884b03bd04c658e810d0dfe249c098807d05be1ab40ab86d50bfa210c402879310423b241cf870d042a189c439843d15b636642de863b17b108565238c3883bf1c0461c410d89861c3408681cd860e34b2086c10d1236055c35686d510862014764839f0efa4a6a09bc68f0d9e0fac4c4410d826e2e0c09b876d03be08540ab82df039a04dc11886d510821f9442180d1021a345c38681d705be338464089b911e6490c49183dd146e307c1a882a3058908560ef82df039a04dc118810d042a345c386815704621b5442180d1190226e462a8c790b52248c2518a3706b601f45ed4231860a0c1c4dc421583be073c16f81cd026e04340ab86d50e1a210c0e68c451902315463c85a909460d6c0018bda83bf04dc0868b8306ae185c0ab86ad052e1b54421870d16c104de38681368337099c0fd4137943204dc92d810d02ae1b1c0ef861703360c1c48482df0fce20444d689b7135e16b41ee85e3059e490a0efc70118b6055c92d86d51086034409b810d0d8e138c741828b094646d41cf81df14562d1458e413794321c2492d810d026e0bec30b830f060e0b7c4d688b3136e26bc251911f0b5a25bc10a8b8b03ae077c372839f129a267a10ac5ad094613ac1d3839f13562c5c32e899f087a098a09bc1570d8e04dc16f82fe826f1c0462d815724b61b54420884301a21c2408686c7026e0a2c2518231190626ec2d6892306b62f7410a80030f86075c63d4231908603448da839f0e02077c11889be83bf18940ef4231a5ee21043f280db24860f6c42180d1124646d41cf84a310720d6c14a821505820b141068436842b0d441a48a24826f055c3638327042a128c09b89b7180e25fa10ac327026e26b20cdc0d1100a496c0ab82fb0c2e0b7c0cd8b77131e2de45c084a3124616b441c8231052a2fe40de81d71c4a2dfa0cdc2fb100a2ea418385ad135a26bc251835b133e1b940de81d71c4a2e2a0c2c6a516a904de06d80ed20d904363638331021a2864098c7010e1a0c1c4df410d8e121c344d481cd02ae1b5442387ef030a04345c08b79170a16b409b834b16e504360c281571352073436a88470fde1c2c38686c7026e3a0c312903102620ffc0cd83c709ca04340eb821521264c542d386910a8213b41a482330b32164c1a58c31153e28d45ec80751fb9164e54b8c29145a164c5ea434b87ba0d2c2f04599952230445138bcf0b2701d410f8fdc8a83252462792d518d913960ab84e38d8e0bfe193912083371b1c0e6870d0e121b5409b8e830c4a1c2c0cd81df0abe210c3c086c7064e0bfc58a8b9919050bfe95e88bf037a164c2cc911716062c441ee8b0883371c3c4a48c4f18da22fc1ee859322a9061650c81571352073436a8843100a06140cd82ff14562c74764839f02ae26a40e686d510821f943c5884310422014384870d194e138c641892d13d9138e27189bb09ca315a271c5ab22e224b42718a971852197458b843d141e2f52271c3dd09c6212c4d542ff82ae073436a88410fca1e2c42188050e1a0bfc1cf8ec9183626d46288c7709cb0f74271c0db13be060427242ff82ae073436a819b0abe210c3c0870d0dae16ac27189630a822c4451a82ff136d150642387ef16e2150458146d798ee2e6458744e382ae073436a819b0abe210c3c0870d0d8e16ac271807d14de1b5c5888e81153d1b5e42387ef10861e4c5b88a710a830f742a085e089c7055c402887d037a16ac4108ad913cd066e42087e510862014385870d0d8e25242c889b3189e31b47648ca701b60f741cf8c2d09c6128490b4185839a1b544218805030a066c1cf8ec91639066e70d84ad08662e9484d4185908620843c088050e161c34363870f0b2226cc2d58ec916020e7c6169171250e066c17f92830dae2a6c03a8b21030a3f1a5ccc5ad16e1) (ReplayFast.packedGroup 6 0x17621e2c3c5109d18b658e8d968c2f183c301827f1fca33ac569807514c117be00d85b300a613b42f7860780ce22922f7c5b300a617f41e785ef14dd17f603f8d968bdf01fc447801b09da02342d9805306d609fc8968fe5002e265401482330bb343e42e3d2530b234abc3838aa500ea30da27fc4ff17a60d741af8b6889db0754163419b8436066c10b43278e0e306a167d12b21fe0c9c13f82cf09270e841d28ce684ff0e8c1d28cce83bf227c10f88dc826f124c276401b88fa1b7c162801b10b23fec00dc2c703ae006c2d98e83058e0dac09b810100fe223c07b80650416065c49b4137803616cc74182c703aa0dac09b827f00fe077c44786f101ee15de1058670820318b407540f7820203dc5e141898312061c6394137858215dc316813701d5144e0328491832e42f2233c28d0c524aaa0c5c9f3031626f200dc5b30036164428980ab126e114636f8e82820b101c89640918e221c1c664401b88fa0dac048808f032e006a048c2c10d1e1fcc16082c703aa2624152868f0d36075c08285bd079e2094228807f08ce171c44780910921171e15284568b7b0dcc53741178dc22bea082c5b300a7014c1604101a0de3da4080911281ef041408b8f2e803715dc035806d01ee006c75388548b671b7c8e244cb9a6e33d46b68d1d099629a229cc0a107e210e2248c967092227ac4cd89db0a7226922cfc29b043e18ec13a459999fa153a2c9c7511405164674582c6896b009c25a45818b62478a2a0c807139a0dce2a08373085a10842138f7289871604261840d083e44ba2c0d1291ec2104c893457390be218481b454186e61504211841b1f1115067bb8429228d14de01383d48a274a5416344f9a0fa397c79a437386e613e420e841f1f1913e67c3842522c113b66638c9d092a32c2274c9c9262913266f8866889873d8c2038f66870f0e1c7a3449193ca27ac2ba8a068907081444243fd87fa4364081905a87fb045c080905c87d70fac2ed85dd22310fae86985d921bd0e1e869841321ad0dee312924c86e745248a2842b1ee90d6e7a190bf082642ea1a5c5ef1d290cae8528fd3047a4302193cd15074233ba18ac29f0d862ba2183c031005e00020f3c1a3103e079a167cbed043e2ad2165c3a519d245aa147c21f156d0a062488cf284ff0fcc36086cf058109b61d285c718dd098e36280e309f109865de85a484b71c7490a865c84b3386c84d91df0865090625582cf071e154a03fc07f1431059e1858b78821b0dcc120407f86f61c3403f40e780de01ac13040d18c4e0a0203fc259021a034403f816701ce4a6c12d8e7d04bf1584352862723921d2c38e883306d6065437b857f13d2248476c425b80fe4a6c0b38b171cf9039e03f80e702190966086825902cf39f403f80d1021a055c12d826d1a86097c24182630d8e2ccc0b386ad0d8e1b5442187810991097e086807f04da1b1c12f426d84b601fc31380d1021a055c13f826d050315848e4874b0e3a06544a389e884ff096c03f810d02ae0444136425b9032096a12fc4830019096e06887fb00fe189c08681570d8e097c94d91c90e3a06542bf828f0cda013412d81bd0e022c7494b809b1815039e3638111238901fe73e870d01a24a6c086807f0246039c777815709ca09fa073c5570af6240c2ab9003180a15ec09f929f0b3e13dc073847c80ff39f438680d125360c5403f82810d5a055c36382cb060e1c04145809b1632303456b92af18720a5c99b84a508821e143bf87c90e2a11ac2748aa2860f055c94d828105963aa410a42cb8d8e1c0404d830685031c34140425f8c5201bc035825e85031b1c7418157021a034494d82cb10321b1c1938e830d8e1c04195828104ff1c04363828b18fe379c61c8c0d26fe0e9c25284411006202c13f91c30f96336c95243278d8e1c041958709223e2c541fe8c47064e28e46ec880c84bf1dbc12f407f8aae30142bd807f12050cae0c885630b3e0a2c63f8c390ad615ec3938c0c864f311c63d937f18690bfe1d1892e85974a6c06886c70efa3a0c84d8ba30c524d1c2af86a30ff613b422c836b018509b6363870b0b224a0c54d826d1651059e385826c81a31c3406841258322158c1a88d47024a059a12cc31f114d04960ae8124822306448e440d19cfa044408684e50d8e1c0404d80d0842b189481885b309a10346088929b062a04340ab8819042a1ab436382590e921b5442188470f021fbc16582ff10420344312832706560e1c8db8679052e212c582432b988616b41a5432798262c0c14b83868597408c960839f037a0b2a12cc625109e27c457e82491d52028210ac1110c4a4a6c12c85b32062134447488e30a1e04442d98157062a4a6c40c8573011a085217fc2ff187508c63128230861f122422d42ff87d62c22088c11116390a56490847a82231c04088829518b61b44086815709460f1c6a7830f14550a5619584c282232c7419582ff0d5a055c2d587090222311c62b83270946210c420835b13c61f0a088c10d062a4a6c17f832b02221c04356815709860a5442186d50a0a316a14ac7010b56201441081ff17c9044638486ad02ae0d3c0888c4718ae21fc19341118d5a055c14a88430daa04443a442958502144c1a785ab02ae201441c887d052a1fa2289ca5911d50cae17f929b0d5a04340ab855f099a134c250839f0656)) (q (ReplayFast.packedGroup 6 0xcc41e38c5a846739f4001929b01b2475c0dcc6f30dea06e20f4c1fd267106e6334884f037223b20f1c36d03d1073e36387010e1a30341988441187104162538104836f037c6e2418da5c630e20c4c00301b237320c2d32123ad04e662d85051895045e4df851f189504265628478820b04cc29d40d98626000e082801b0642000c12f80d903ae01fc44793150b4e1894818827b257a0dac119897704c22c3484981090e0e2b7c534925319ea01d47ea410980fe223c5528c8519162e1c649859f17bd041688f825e81b3006c00180d906420b0206cc25f223e041406c825f04c2000c1b5801b063e0c8417d8139181e281c6b68bcd15be04240c2862724a6045c6bf8cf50f2e1e643c787f10aaa36647658d37087a30146a5410980360c845e6831f140e000c60782fb14d2494c08b8d7f0f2e1e643c787f10aaa366469b843d02123014606410986b204cc064810905161e5c777878f0aaa34da0c2c18509ba083c33841398e0e0362082c70d01b3097c88f801b064201fc63e8aa5170e000c5ef829b19261acc18f89bd04c20dac12f82fb0d4a322c06c85ab043e1e5c3cc82750f1e20043f886330c76155416a84a11b32321462c81e3087a17dc36080c317d63bbc1f981b7186e0f3c17f90f8813b062409c818d14ad000e0e7809d00060a841a48273013e04141278a22854b1c3429341f38c061fe2001c01b04be000c104866e827326f40c48a3a813b006c371825f06421a941528aeb054a097c42b86a5013a441c09c86490c8e199c4b289368273097c150834903e6215c2fb813917ce0fc40a980a08273097c150834903e617dc152809d0ac6006c190827b00fe0c7c09c85b5072e064c03e8d96854b097c88f825f05420d241618649054a3c2a161c25f00360c7c5f382610cd20af6378879c854b3674001426180360c848e2425f80360c8474141cf839e000a0ffc3a7252607fa09cc00305420d2442b89830272383a06cc07f19162e1c55280d917bd093e6ce8f0a83e707cc39a8f0a84030efc45c40f58ae60ba407a82e68317232c5594187940e29a456f8c93030e132a091c48f0b15041604f836f1d7d01460c589668037006c3798451049e0144033810503ae4b04152410580361bd4028824f00ce048c22885b3107e003c44180538c0e0f12028c24f08a2139400d834908a2093c2d986df14de1bcc37a8351069e098412f8dd700be018c15e83cf05820dac028820104b604140299127082a44aa15ed1850ca621aa12fc4510b661b7c028820100360d241a8834f04c20b04537836b0de6096c2618b0d079d096e74a86688403014400d834906a20d3c228824f04c216cc36f82c114de0dac12f83cf0402375c03f827f0bfa185c8964201879e16f2028c01b06920d441a7845104c216cc36f82c114de0dac379807f00a2375c15e8201261613cc13f825a857b006c1a4835106d6114412782610b661b7c1a782c1058e01446eb86f305861d1c15e926f11461b6424142bd80fe29bc1b5827f079e096e2ec8fe480a3006c1a4836b08a2093c13085b30dbe0d441a782c1058e29bc37486f30d4a014415e820109861324167802307ea0d02028c01b0692114413085b30dbe0d441a782c10de60b0c5ad82170e8e096c5f580511145096e03f8a6f06d609fc1e7825b1fca13b42c88ade859f17c41cc84c8858f0d3c1a4807f14de0d4412f827f079e44ac896842722510b0603f888e854b40c40cd4261849e114413086df238a220c07e426188a20a9400d86f509a6207413042a583ae4c5434c82c284c312bc266425b96b6022a029c27f00a618242b7424f803611441a886f50de616cc13086708403075c0ea83cf07aa0e3c45141239ba61424094411780fe2b7c03f8d7f181e324c8518bcc8203051c3818711184903de5ff821f1595006e00d8637003616cc352845106d6131407b8627049e220c08b80c3076e0e3c12d40f7858e075c0e785b30036114409184c50202158c98581d506d601fc16786df068a223c1f6846705824ac415291e110b203dc100820b0b3a15241c1844f11520abc1818a5d20cd0fb600d85b30ac6114403f82cf0dbe223c16381d7039e048c262810106d60b0492f83b707da221410080f710b10b3e2d9801b08a20b1c0eb81cf0246131498586df06d601fc4478a0d059d13162d98451036616cc163801b058207540e785630d361a3c15284c523c24ac2167c3cf14de064c167446784a602240ae846689db43e4856823d1fc913162b18ddd180a15ec1db839509e90dbe04f836e892716a42f08e210b850a3e68a828f17dd119e0498890820b44cc082913887070dac1c1910d1fce08ec87f444d84d60a4a1c1c36b112e44d489b8fe708c24b2a137c4c504de0d8c5b58bd48257018c0ca812a86f716447f64377990a1c1c6bc40538c12183c685401b80362f24029434188b6086215fc7010681047615f9065023a451c2079142857f242c1c191450822450208ec41b08124542029c053039e0ddc02990950d2a471408e8053039e119c741427f84fe124c686405388a21b7c02981d706f5014e22885b306d6006c27686a500a6220c1278627132a1b84061807f089a36244478dd709b9014e00d84ed0b66014c22885ef078a29bc1e7808d06d601fc2fe888f04fe3f9415f930b0bb10afe13f8ebd0d4a0afc34d868f036e) (q (ReplayFast.packedGroup 6 0x157c0c8816d044d0c0694d883f1cf9074636181f5109a3f3c0e882c085ff1b1c3ef87db10fa0cc217ac1f522b64c942c3821085e32d641858c86849f1b1c380870d049e28aa177c00f00460f5424042eb8d8e1c0438682f518710b9e05089cf0afe0fbc175928b0d3612ca040c08107a90b7e5628872859709e493742398776073a082c9c5266501560828055163905362ba814c80ab0b7c94d870105ce01fc16582f10d961b4477782fb0d8e3a0c02a82c1109d0156177870d01e203941648a2b00aa08e4920405598b6321c2d4882d07ba200c40587c10f72178c21780551776426c717835a85971c34178870105ce0bec03f80e50d8e1b4417f81f5054a28ac001828b04860b2c19842ff800601fc07286c705eb0a2c64385a90486151a178c70105ce1b1c0018c7485d30e9c26342e785ce0b7a031c06301410b9e001807f05d20394363870105ce1a8c93b870d1d0647146f3855f08b22a9c177891910161f2c6fd92c3181a110419842ef8d8e0e7c1d1825914550b9e03f80e50e021c3437f82e685d31c3403f927701ca1c045f08c8d05324be437f8aa684b30c7412c91c485cf2c645538c4b04860e9c840416785ce0c040b342e796120c1457342df8e02354a167cdc717c10b1e0019276858701d42208ff4858307d4152c067042d0a860df80751f950a7e0338538853703344aa42418ab20902142d2370a150a0e72e833c84bf0e243cd4253837e1882119c4250505075e77c8918839f0c7412c41b9918a022c8ea866e83131c243868323236a315a09fd2c1210e07d48a9821701561132082c105258239f2082c6c7238a1b1c74181050ac618942f941059cfa4a6c0dc80030abe0414312881906aa075a082c003020a06e495e813f0abe1a8422c83b9165a062436881cf15263fca09fc869027d04163638e830d8e471408281b915f23bbc119413f879a097c27441058d8e471438082530372055c09f861d0daa210c36d86c71bf6073c3868c0d1bce316c0828be0827f1c0495e8d530372157c350845902ae094c30e86d510861f141cf813f039e2a4c235413f83720f342af8869027e13a212fc559027f04fc120425383721b1c77791c4849b1c04386813883731b1c74188190371090e1da8b188373000c12986c720aa090c12986c7166a055c00181b88487094c0018157049a090c12bc6c720a9090e08b8242849b094c00186c720aa1894001932704a6055c12b83d91636460c126820f08720fbc4764257854a06e63639297051606e46f3425384a61b1c74186250cd22bc447642538d8e3a0c95e8e7d00fe1a8498a86910d321a2c2d881d517ea0ffc022880714550936855887b205d090e38086c70e12093468d81b914cd07a625486c501c64b7a0ebc6a12652173a0eac0e30f69072609792ce8373033c339927f0da906de0678837266d063e6678075156d062616885a481fb1c8c85940d9808e094a046c0750882174a00dc0151749000e07e801b0486006c00186c3053e03640fa82f1062a1bcc0c4401b800645cc00d88810005006e7418003031e006c58691c48037036400d88810119061e6788570830b45cc8e241419c323a0a07ec0d908f9023606c847d01b2095c0a080fd011905068b9801a820f213c741408d811a095c06c801b053e1a948eb8dcd0dea07240ea8e83037207a40a0810705ea061425c414181b2006c8eb8dcd04ae023474181e903721bd43468141030e0bba0a0c68d01b2006c12b808d23ae1bd41b6809f0282009c22a854d036e16220a0c68d0dea05042cc81b783723a0a0c4c36d04ee19a474141879a7a16620c2cd3d0739023606c801b22e6036412b808d01fb1a9400d829f0c3e12c437091d71b9a1bd40e481d715fe16e43a040f787ba124a046c0fd01b2006c0c78257030e06140c4827f068602348eb8dcd0de61bd40de81c91d064c2c0f480f704be154c3a08d3d036e2c7c177425f896e241c7e140f7887a4cfc07b829b10061f5c1bb82c30661062614f8de8830f061406c801b031e03f40c4818704fe0f3c0c98dcd0dfa0dea07bcce714b62b2c6948d6101ee32e403a83dd1fad061612b886901b2061400d425781b2006c8b982cf01fa036400d82a10d8a063c14f86a523ae373437481c903ae1bf439682851b2e2bfc12f825723520b1c16042cf81b2006c0f182a0858f2ac414542c394da494c6cc41f383e60dda150c0d9003638a406c801b031e37340eb91d70de603f474182a1058606e48e242c3a6161bf41e7827f19ca0b0213fc27f127d0b061988c0d255a11047f585c722050a8606c801b01fa063c142818481ef03dc6b2428592a2222446e889f12260a14498427b8a2609ea0a5c14b2012000214dc5c51ce616a46b8427b89c61242130c01303f503f607e818f000503f607e818983ae06220d3c033034d03f616f80d908fa03f212fc6a523ae37343748aff13050616257818481fb39f407e8627253619a458688ed0bf6122442441a985224c3a07ec00301b206a40f180fc8187390c06142338e021c346a240fd800603640d48e2d0d8e03f44cc91c481fb06a436391c51d5203f20f1c4a9030906a600188810351045e380870d022d06a6001823301ca06a436392af163a1c04386828b154630e431189be835306a40f881e28467000c440800301ca1b1c1198a2b163a1c04386824f8516) (ReplayFast.packedGroup 6 0xe342e64063844e0bec0a0862500c607c40f9822e80c7089c0a08625030a08548b986a103f2213c117867113e219a4088810700c6009c78c84a30f62080498d812b0436218c05f895d1c3d02fe63a8993027602fc07e85ad0aea06ea10dc62506220ef49734201840206220fcc227028208540c29173001a08c494b81c7001a0a2c0dc8a3104360dfc95692af110e07e210dca310ff2128c95692af074228a20c4c86303120bec3a68775043508561138185042a050617d8140844f004c8b98d96840337bc100421b80ea00046eb88c50dfa086a100c3650c560ef450e918483f301d400041f3804e1a8436182491bde07d42d78455018619020ecc1d903ea16d44c38b130ba107c6361902303ea2b020f4c7011511078e4c8847e831b0a2c198818d2559006e6a688668027000c009801b01af035c43741378a4609fc1e78137228907461558af4835f1a5c34d8a7c81ef0e94593401b8036035e35f8e408037035c00d8003002603dc03191c518ea3a0c05f88d101fa129488f8189252e1c1c0df89bd019a06341868862831b0c5c174414d88b649ba032c06509c5035e00d80030026035c74180f7238a447c0c480630222041c63a80bf0d6a16a425192970e0e06fc4de844f1db603343ec8e2b2466218c09581691619035e00d800300263a0c05f81f501ee018c08884a3238a0bec63a86b1029a03f42ba818d02560cdc06b92970e0e26f422790751db506360018c750aea1ac42d584a30376218c9378beb051a18cc0c4821f252e380c982414d83ea1b0c370855715ba0534323864906da0d9c153833705224bfc9a1926f140a0e74320414d8aae1b0c5f585f5251e4d0c1ce40f7a38a3bbc0c682a70036000c0098111238a157c3518c750d6206bc08385a91d0611640c480bf0c76074407e814d10c64a5c11c81bf01ee26020e8c00318ea18ec2af86a308b21ac494b81bf01ee260411c8b5d04f503de30180f6835f004c15386e305f61b0c0fa918d0d2e49020c6d1c50026006c0c680030222041c2d4812b18ea02fc31d81af01fa15d4253814d10c64a5c3838239053226f44c085110fd506be00180bf1d0631d431d85a90256157c25581af043e4c1494b90b51045063617d8013031a3a0a0ddc44117d20a6494b41afa23e06220c6c1f50d8621c456e4189954a21b453c412b8eee2f7a088cb3d13ca0c2462c410793f632141848b5681fb2d044f5830918cd02fe1ab89ff0612322a031c9db18920c2459c40138026006c47f8ec48027061447f80130b760bec03180bf020d018e0c6818900c60a9c0c288ff0026000c00d82fb0222038c0b6826305e604ac1b3827d0afe064427b8675102e03f2088c28b035e04441e58b2282230a2c0d781111556180c56941afa52e06bc088c1bf022106be5558abb0a7a2b4a0c4c189031b447c0c64189830a23fc0098003003616ec0c681e304fe0a2c66c929714620cc44a992ae80c70bec2dd8013030a018c05f88ff020f406c08340bf800607441608dc3017e2d9a031c06311fe006c0f9818d031223fc009801b0b7622bc13f8189035e1fec0c2826305f6004c0f488ff00064a5c6068331094a4bc40678a1b255d06be00d88ff0ff2006c009806303d223fc00183a506ee4a5c0e381110b520ac42818c9e80c7062417d818d0c520a3433583470c8e1924031418991fe000c94b82fb0036004c0c2818d037623fc2dd81e906ee28c42d481bf0222038c1318189181a09fc25285c510161f8426380cf2572049a088c377038e06bc08882be8313000c0c480d083d323fc14541bb91fe000c17a81e3252e16ec13f81bb0662071c51881bf1ce6202c3f08c6f0ff1078e5fb8bea83bb128c2818b44838f4da462c41bb9892347455b8bef051e34541ae82990b5609d452a863304a62fac66741af999634dc6bc81118c0609b2084caad037e2c92082ccf5074e3472009c11105f6063450081050792004c0b6822702124902082c2fb022206340d7855f1dde0414314828d1bf620244c6866c835f019c84d90bd032a4d9c5398b3e820b044447f86a300360bec777810503da07d40d7868d0d261a6c4ac827100be201c3fc41afa4820442082c5bb0006157c92084d3095a041444683d2831b23fc7414137826e35641408cc68213071c0f6822b0211044647f91c4821307b40dd89751f85006e754800304ae000c36882fb0dfe006c94d80e50b760424131811105ea1b1c74180d105d5044638687010d8e4a5c1458aa7181a04440df818c831305b4071812b032209f499a805f03c202840f8915b264a47bc109416d855207b48b641099ae6474c0f186c51dde01540ee81e88037000c368824f02da1bfc072929b021206bc5158067109e006c1cf8188835f06bc94d81090e1a1c041d281f905e106be380824f16a504260b6824f05f602fc0d7401b8ac2042421a83f7267e47242ce847b00363aea05fc067068e02fc36181f5109a06cc59f820107e219444ea429f8d4e209a127c16d0dfe1b1c94d8a011d06089e313856523921c740ca886b090e2b8a0b6c00302da1bfc36880e50e1a1c04363828b252e2a9c61c8c5b074e46d40df82fe83f313ac62d41af81ca093a0c4c87915860624948891882db000c94d855f0dfe16ec17d830102da01541138aed09a206bc73e85a5109e06540fc829e844f157c08284d282db))))) (q (q (q (ReplayFast.packedGroup 6 0x43340fc8f47035e094c0e98eae842b085486b845d08c2119486a933b21a1094e0fc82499e8e08be86c822b821e409210dc1f91e8e00bc86c8215035e435c4a1872b23fe05bc844822b21a208bc22e8461043508ae0fc8f4721b200bc0d789430e5647fc86b8465045d07e605180a91fa642840fc8151204907e60518fd321ae08ac868846521b202a48508597015643340d78a2f0e7a1e940fc849e845708ac86980ab219a08540d790d7012a3994733838d08624bec1fd84e721ba1794332866f028d08ae0518fd30152428486c821521ae08ac868824908ba118486a838f03da093e0b790888493435c05490a101463f4c86c8b4d0fa247fc117423181463f4c05490a1045f44c4812422b815242840518fd321ae11945a687d30f4e48f481241a7a19a42940d38a7721d9089e844821ba696435210ad0d703e7436c0f982018b1e43620f9d0db014e3f4c0ba90a1015208040f990d4840302a47a3802f21ae06bc8f490d7012a1174232917921a107e633290dc814f029c0518218834f3d1c0d390a483e73d1c01790d7035e2eba0e9c237047e08ec8528d9d218106be86b90d90353109c86e418f9bea37cc37b416382d6030610e80c082b3261c17b40fd8006014e0d7815901fa168c38e859d0ac6014c02a81a90de215dc2ab858d0ce2074c0c78489232e114c45f8029002a058a0e9c05303e6055c0e941f38b3a1bc40d78053009e12340f990230b0217320f9c59d0de219c440d8afd0ac61c7402a81db0141074e2d1871d0b3a158c02986f100aa15dc0d4815901fa06bc32b858d000240f48258f2903e641046dc8768835f056407e85a30e3a16742b1805300aa06a4378804f0aee155c84d86570b1a20bc000818f02ae411c8258f2903e611843b4851f1929063e00090491e4e41141838bae82b31674378804f0ac61c7402980550aee426c0ac804b0a81056638e859d0de2158c02980550aee0dca07ed09b0b3a013c029937d26f6158c0678a4080a7014c07e859d0de230ba07ec053037a013c2ce856321361c7407e85bb04fe4a5c0ac8a45199e356c6774159a52e426c38e804f01fa16ec13f8053037a16742b181d302b2063c1748677256617120c7c18f101a1e2415d82b900260a5c5cd418f9ce634520acc7df0fc61f6c3c48e0481fb4a5c84d8053037a013c2ce85570ac61c7407e818f02b20a2c0678a45074228fa0acc053037a16742b1909b0e3a168c0c181590e3a426c2ce8557009e063c0fc839f2046014c2b185a3040233040d788290e3a327466292c91995080638e909b0b3a155c027818f03f20e7c81180530ac6168c31983a119d606bc3f18815239a10242108cef19ea16b435785e083f3340466b83a11959063e2ce8557031e319c3838d4a831f426c029859d0ac61c742d1818f03a74afc145418f837a158c0c181af0fc6269c0acca4d03e20aec3c3875502b2074c0c741f1802625ca0d7c1bd03061d5c3c482bb0572004c14b81d3035d03f613f8a5b1a76343425280cf098e1f8c3c482bb0572004c14b8bb680a7013c2ce85570ac61bd4378909b0e3a18cc0298e01257a23842e78ded264e206441e91b301f9014e2ce85630b461e7c8d5805322b2065a029c59d0ac61c742d1879f051a0b44027909b079e155c029848d09fa07c422d40fd808a169c34c928b100e03f46548c9d147e32b4662836117c5014e08e92bd164632e464e8a3f155609fc150404f8e3a16742ab81f90b46158c1cf8053032a013c02a86f12136060c88f867122b20a2459f848d0142222448988b7123a24c453a889e83f3370c02941f19112244c45b891d019e15ca029c59d0ac61bc42d186710522065a027c59d0ac6168c3cf91ab032e45640f8804b0f3e46ac2ce85630c8a09ac84d871d0cae082c0298209167e123405084f1009e004c03f88d4809f3d7c8909123223a3a3402741f3805e00dc79441f18d561e7a0b3c01302ce2cf45d082fd18b107b62a4876081d7101406b8af307fe009c07584f883bf0dd40c3871c83b3000c94b41d58a6616120e8d11b08c23f8a0ddccab0e0e30520d8c413036106e6383899c83630c1c02c41af94422a147e48b94835701c431283d9061e19a205ec69d233202f44e941a9814a0a1a0c4cb37086d0616009863082db004c4e341438356000c0f041418db22bcc23c413f837e2d92086c1bf0532087c7398abf100620345688773021a0cb209dc45f247104ae7178b5f080104460088536820f493c26740fd828642ca06bc40107fe025447a40618d46018450b81ed099a034634681ae80c71eec466401380c6004c47f8ea91d89030e0ef895080c7000c06b80138006004a02fc6c503a1004e02f8d251032030c00991730e02018a061cd2500be20648b98013017f31f43838063951235b202fc0bf01fa061403182fb05ea030c80d84b519b205b407180d100aa06c40ea862500bd03f605f818505f6030c07e8067109e0d1c9b382910a7103f60c280c3017e018c07e862503e2336412d82310372039438082f10e1a28ac56b8c5b07ba3fc207ec06300262c72061ce7d00c502fe12b806385f6089c03180bf03b204fa05fc063044e06140a08625035240c405f867111a219a41178289155e004406182e6817f089c0a086252062018c0c29173001a3bbc586818903aa12d402fc0e30d423d7402f802b09f6) (ReplayFast.packedGroup 6 0x195c86b9025006e00240d7802f21b6163c05e876908ba3d1c27e80450862458a017c16f035e435c01a8143214200bc7a38045086201a40bd8126828705bc0d7838d006a04840a18f470862054c704414380e2409401b80091ff22e4422e81ed028642220b7d0d90cae435c812803700e60024869840f017a117423090d500e20e3c0b790a103320da40f68545211213340d38f47028606c20d3c38f035622f20ccd0d721a6436420786570012436c26b858f0ed212747a387d3244e05fc86e83e520b60fac07e864e82df409401b840f017a118486a845d02de05d484481ed21b5062e8128151005d05ee27786d882871cac8ff9025029e00d40bd817921b6433c243897b12d6050a0b8c04507a2437486b8319028e196433290df219a082c486864a805b005c01a849d11e21964866802d21bd04ee8928e8f0275029621d80a480bf017c86c416ba1be196486e415f9cca399c12a41598846436204ac45d093100be0178094828743042f490cc826314cc2c5402f801200bc7fc872b23fe01e4221816f08ba089a087d15906f9042e26a84d907f6122c86d40a58012449439987a50e5e1dac295813b09aa029207cc58f21b6122c2c140a98b2e4282052c6d921a9017e20a90dc804b05dc82d4009a1ae04c481280a5204a002482d80f921b1002600480f123ce02a4850864f0dbe16340018405204a056c844802500d6436402f84d520064374219810b0f66489c3b587d311e2433408780cd0a3e2d040a1894107d60dda0a1c99303d6436c29a90d4821f163403085288217434c95b83e521aa09741f5406182ae437202fc0f101da03a4013800901e201ac05490a102c2479c7338061004a3994219805782be058437b8b9f08ee22f2012c009015242840788e651cce092486c902501f2416c8c8815b02c2057c327840301da03a406880270b3a122c37b858b0a96154a00fc96b0431002608580570012409405280f10152428407480251cca399c07680d1268600d410590d922e6193c0cb8563248205ac3e785e706560aba004c00900ae02a485080f1260e422400f8179219d007e22b801f06de25aa004c4d500ae00248688fd30152428407886c500be409401b81310292437400b80e5021e25ac93a8e9f02b2434c0a1841103de21941bb90d509120faa0acce9f0afe437424683ef21b2437c85b84270cb2331a087d0dd002e3f4c00490d100ae04c40a49025006e017c26a80f107c20aa40a1838d02b24364022810f1e8d050e86e8017006a434c208886521aa26440228f4714be0fac135848916d902960528f46826302a485080f1025b00d40cb405780ae042e82d90d901f2409203dc5250dbe164a02bc00921a2086401a80f114a2433486e866504264364022807b00063f4c812803700ae172c2e481cb26be0f045a480b72112053c05e846121aa042c09686df07b214942c9412d87820ef42b186df07b24ac40c586d31069042e1ec812c80af02a4850803501e2065c7e980f10012434410c90dd002e409401b90cd0cca01ec0a480bd08ba042c074802500ae0aca085cfd30012434403d90cd006a03c410c90dd0cca294421890d3204a00dc05e845d042602a485084d510ca43541c78813101e374a05ec68100f101ee0788035080a2942021c42921b10026004803b883a4372004cfd300123d1c232803b03ee47a439987a510b900267e980090086429481290dd0b7e119401d807b0f4e0ebc26090d880f7119405490a101e21ce43e98a2f093205242c6935c8013437403d8fd3041642942df8465007602f451787390eb61e9c91583af204a002406681c4817b02a485080f1006a05240cc858d09321f4c81287a701920eba03dd0dd00063f4c232803b073e02a485080f1006a4334109866509361f448ff8a2f00f6052411b823b03324304321814307b2073481240b988ca0cfa054d02502164362053c17b2111029608790d8814706048674035a1ae00d40f9409582ea436a047c175214100d60538035011e42840b98171219e02e482d408f806a029c34c868f1cca399c0548f47017a0294868808f012a024c4be90cd12d23f4c0548f47035e435c051845d08c243541c781ed211204c40d38a828263029c049808f046e08fc11d90a5218206b402582ad0459028e0d78ff90e5647fc0178eaf00f2028c0d39088814b025404989691fa602a47a390d7014a42240988b93034f053c812413181523d1c01a80a70d321a3c7328e67017b03c447b83fc814b024c04a89691fa6435c232808f12fa43340548f47035e028c1178eae8147029c34c868f0d36024c73282370476069a01ad0d709aa0294868803501463d1c89287290892230c86984ef20b602f407fc17d219d028e05480a32142434c277817120b500d601a80a92142028c86984ef21b203fc82d40a3814a43440518fd321ae119426a88c30f5e47fc118403589aa029486890d71e8e07e48698035026107e627783fc834f0a0c86040a5814a02f60538093017a416c0bb908906720db205ec0a705ca27e2052c4d5014e1a64347869b035e435c04a8093011e399473390cf014a3f4c0e990a1015225f47a390d902f205f4844905b09de434c1158ff90e5211241ef92b7070a43540f680bd08ba069a0e9c173219d029605281732141029e0e980a71fa5074e10a808f012a024c10d90a112fa)) (q (ReplayFast.packedGroup 6 0x135c86d84d50b09002e01790a1008e00d426a805721a64364013819f1e8e105c81280310292001c86a838b0012037c02f80051fa601ac0ad9089016a10d41c88059001600aa02fc14900be00147e9405f805e428486990d909ae436c26a800702b6166c2a98584804f052401790a1008e399473381910ac603b40748005086a03440138fd3099a2e7c1c9847707ad015e0a484d5005e428402380351cca399c08d80ed01d20344008802700d2193c9208433000a015c7e94047a1a6416c495804720b6001c86a90d300ee017c95b4077a04a001c86a838b001200d43d787b30f7a467c22388b502fe05dc0be82c921b64224867806d12be0dc48424067800e435400491250e521ccc47387a10f4a198491a87830c6a14cc96990de808f416c86b845d000e435401790a108c2117c7e990d1009217b40bb9088805f05d401781d28087117c86b4041816a4222017d0d921b6001c86a9025001200d486b802f0b2e3f4c035895f21be01047a38031027610a44a1876921a21ca4399865f00921d3c3d290cd012a022474c80d9046e430485281a50445010686c90d7006a436c0178fd300d6257c86f81830086165c02090d3000e43541c590dd0cb238ec91387d310b5010601a806b12be437c00390d509160104050897b04d2430486688d30cbe1f5412f879121a218fc1c6843115a9010e86c84050836103c8f390d121a629ac0934041800e00d491f897b210900ee3de81d5246900de00b80350cca19648668ac721bd00966a08f8b02b9007e00f80fe800f009486d8007014d009601d80251fa611c423a8037204a429486c90d10982405c86e85d50dbe16fc0ab8d0c806f00ec0128fd3006e11cc0af4037a04a00947e9803b08e2434486b901708ea11740039089016a00d47328e670082021401b83932141010681290d9098200f420d80090082011c7a390a5224a1cac3ac91fd075e03540df8971054a2aa201dc03b002a4b1a01dd33b21a215142439025000e422405a80251fa6436401a8e651cce021c0a4803721420584914863d073a05dc0bc8b7d20b6433c7a382ed02c900de1278007800e436c01b8149007500de86c80251fa6001c86d84870a92473c8689025001200dc82d80b310a61cfc224931d046a434a01bc0251fa6001c86d92a102b642842a48487239e434486b90d9006e11742db841b204a130401e8385072a0ea486987a70fa62d3201bc00721b615249684007804a3f4c003815b011d001e01b80251fa610f486b800721b2163c2b590251a8211c423990d1202e13042ce8a48806f00947e9843d21ae001c02090d90b1e01c48128009006a05246a0845d08e2434401e84c1083612643e992270f4e1fb4326817f075214c4869905b070a01fc2428d3d059a261c5674025a04a00dc01290a0806f409401b9089029e001201bc43d006e001c86d800502924a84021404ba1b240940048035023601a4008804501d243446f28550806f40940028149029e422401b8043a0b605fc86d803b8a9245d40139194806f4a848c380b726ae1672017d025004b05440024007a1b243548128f470062002486b84290b1e01643b487290892009400390d10982193405290d2804b4354244816a800f436486b858f1e8e10a400490250062016439987a5093211748de85331e8e436486b8429204a002401880590e521ccc3d287fd0b1e1da400390d309ae1c0c2bc4007805a4372002c005043200147a390d70086001402582371e8e00ec8128025016a422401790d7006e00245c8845d08c243541c781ed21b6062c8508bbf014500160029025004a02cc82d80b5211202c401790d721ba002410590cd0cca001c0a3842721b1001e033934308ae3a7c0728a02800b00bc0398035214a001411b832b047e43341328292800b437410b90a5204a009405a90890166416c0028007007600bc86b8037001201dc39c92270eb61fb40e081c3018a01e450490d9084e051c305811b015214c203cc4050862019c869934309aa0f7a025cf4700123942012c03b204a00dc00480b9071e06bc0128f4717223fe422e872b23fa034c25d8079042e012c21c83d080f3409401b8009017206bc0128f4711ae2e42012d0d7007602e40d7802f008a009421886d91c12051c03c846f1ae620946f690dd041619948664079871e458c27e4025a1ae00ec86c80b9035e409401b800921a601e422e802501a61d143d5933b21b6135c2c7852a804b01e422e90d30076436405c838f004a135c96390da804b435c01780b900760e3c03c845d004a437403d8659118e437a03dd0d721b206bc004849d0fa61fb4366852e804b12ec22e90d90b1a165c2c784952142436c0f6807b2112046c0124079a1ae434c86c80b9035e409401b8009006a01e405e87390e7a489c3a187a501a612642c7850121b60f9409090dd0cca0fac13590cc8173436486b9025006e002486a846100f21ce43a180d3035200ec0049025006e435c86c90d508c202e47a38045097601e439e87a500e612642c7850121b62194869838d08624bec1ea83d10dba18ac77f8dca817310a45c8403ba1ae434401d90d721a2002481290d9145e1ce43a184c110a6001c05c402fa1ae409401b800921b200bc868841b098228bc05c8739000e0372017d0d90cae435c8128037005e435423081a9017900be0b7838d21b2) (ReplayFast.packedGroup 6 0x1c1c2368041037e447c548409188da01046128091018a447c08440c5808216a4537917322b20dd45c680590376282c21f87850efe32943ed80fb0b8a24d405340bf8e0e307203bc51b00ed02f63898d2681633424051caef223e001405f8c49014600c441540a3800a310454a8003160e06fc05f8c49017a310c2d488e522e62ddc1ba9159052e3a0435b8c3b135a1e143bf80fb01b61f6c3c58c3d05ae04fc977855709fe0e7c60980a323821bcc34792d9016102fe0018c41017a310c30086c7152a2c1c0f8833b066a210c02a40bd8dce21d2058cb2b0f3901de290801080ab1c3407280130d8e471402a8eef053e01dc36a405581ca004c380870d0d8e3a0c8e2800518fe312c05e86d5022e04e428d80e304c628ac0588cd9094a015465f85a900061b1c8e28e8319b21c34625800518fe3aa412181ff18722a3c0a64055800a290c0d98ee90722204c02a40bd8e1a004c3808c4b0d8e3aa435486c9053e321c0019297017a08444df40bd819a19ca05dc2d3074603da05cc703014d02de05380b58e0a2a32059c1bf1dfa282a054c1bf0535029e63480a7015e352c61080a91a0502c605791731a9502be3638c0c815330340018b4306ea45cc8ac8d21092e2eaa053c7131a71029646d8242814716941d68048813b0324014409b8d46148c75a409597a203ac83c409383d202fa047ceef0ec9019e063923700cd014604e80508113075c740402f92c200bc50f80cd1421021e4038af306e502160028e8280f734bc3838c5280ef01dc5d84079832a42f203bc50f049a4a6c0ab86c70e0228ac11c870d06623a0c12c8c39000a426c1cf8b1d0ad63b2440191c310ee01c66fd8c0c80cf37ec52940618ce219a436f86e7041e061c07e405fa23e25e4383896e80b71c1c3fa40598226272a02bc6e703bd014e00980ee8097004c04d404981fa42da00ec0130039011e8b281248087004c4824041864e32ea01ec1bf043e0a746bb877f15a205e452a403b9b6a3b9c2068ed4801b0a8c5094005801a155c00285a4806f26b438389dc801b00f4312800d0cd20f64247826b0caa4b042d781fd256a00da006c00d0c4a00de01d80990b1500361ec803706ea003440c857f25a2116c4628040807735244ae4037a392001601d80370c4a00f41d6867100de01ac03880171106000c10481fd0416001403f88c911f2244c45b82fd03a24472002c2c9002644747af91211fc643dc0028429001100f6312803c80833aa400b889f1112254448982c3126100f607e86688077189480e938b075a03f201bc003203a014c9608625203a0ccc1d640358c4e222a018c0f1005900be06480c715c900b654e802b80060612014c97f0e0e262a013c56906a6020c0b18944803f00a400a81e08023324461f400b99f2278428c8d228013211402d4007812609ac48b4005805e4284013845d003e4344002801121ae001c86a84611fa61814733838d009200240058f47080a409401880590e5647f40a485ed211202d406984bb173e0f5a013c00900163d1c0088405204a00c486b80590e661e9486e90d90932126c2c7803721b5007e0088405204a002c7a380310012007c3958058803f409486c84c10012002c7a3800721aa0e240088031080a437411990a5005e428401a875923fa0ea422e84631fa60a1c0a4815b0082214a008c00b1e8e004486881590022434400390d50086007c00480111bca409486890d909822704005812901c2001c86a802721b60e247a38031005e42841d487a30f2a1e8439984451cc23fe4299908924223f4a013c01f002243440058f47000a409400484ef09ce04a486c84cf0982108c4e0401fa1ae001c86a801121a2002c7a38009083e449409d87290e5616343d0803b246a15b486d4011a1ae4374812800b1e8e00c400280090856016439987a50022416c535802d0402436a008c00b21ba005c002802f214205fc86d848b003d002e86b90d921ba109c86c8005001610c41c6802f214200d402280690236416c08581bb00223bbc0b84011800a002c21890d9071a00bc8508035008a01a408d905b021606ec003802721b64bec27380111bf60f444128d8d0ab618ac05791af08fd009e002800b086200bc8508035008a01a408d817f20b5004696e80048017436486b8005000e4354812800921a200f41c4841b08be13041d487bf0f5214cc3b590dd02ae14c4296858d09aa03e2002c00721aa00148698011256e1ecc3b5800b0b1a002486c80610a5d004601790a1008e434c202804b070d002e00390d5000a434c95b87b70e6600bc8508047204a0024974864f1e8d001601790a1000a002c01a819c8017434c86c8005005e4284023858d21ae103c0088f470236002a008c02f2142001c86a9025001200c409d805921a21ccc3d2849908ba11843028fd2801700bc09690a0800b015c7a3814909aa00bc850804721a6436420b84d721b6002c00880e90322434c0028fd321ae012403390d08017434c86c84d721b6015c7a384d5005e42840238e651cce002c013819101da034470c92370325009e86990d9082e009c02380bb204a00c40a4802f2142001c86a90d3071600240028fd300d6056c84490d7016a019c02c90d10e520e441bc81a10055009e86c9237021e0a12005c4d500ae434c0138047000e002c1978e3300be15742a9405fa1b2))) (q (q (ReplayFast.packedGroup 6 0x26c2028cc0d0dbe03c460680b7004231343738059014e0c6c5bd80ed01b6018c028925d00c10146028818680c700846308c650c7217fc325908280b3008462f4051824649a2022c6e700f5010e1cf83a3039e00b2011c021004602bc8ac8c668047008c01089b080770e940164023814e3034010802318be007696b801c8047051400180211616031c0118a99016e30343738c61006203c40df82b7057631943c383750fc2012462690711a9212440584023814e447c00e40218e0e029a00ec7030039007e21c843b0ae20fa41eb401d8e0e319200cc43115e5001e12580071409005e7fd8858801f1c1c0584009886e00b2003c009000e008400e802d001e006400b848d044201b46d1401d841e00241058019000e005c24682210db20f6c0078021005a1bb4350869f0d461bac3528479003a4ddc7298eb10b7e09fc00f8042803b0024003801700321234110800f005a109c20e8ed2803300ec007802100121a84341867f0d3e17e400c828d0046369476e820b00c60072011c009001e00840168411004636b41078eb08077003c00b8021001200b4003834b040a3c5a007c00f004208146da400f802e00840048007001e3a546da8ee7041e3ae4011c009005a001c34f86a500b2059a007c01704d6008400786830cfe17e46da848d1221007e009801f051a01fc028401780d60084004802d0d46005c0fe8205040600ec6da8d9b0046004c114819a802f01ac00480070d421a7c3758045041e01bc12d80190122005c75c406f80d6007c004802d0d421a7c03780190eba0a341bb860f159101be022820f00d61a7c3528ee71e1239dc75c85df02d90116022802102ae36d2022c06b0042002400386ed0d3e1bac1bb80450282028a035c6830cfe17d401d8cd2808b008400486a10d3e1a8c022403b8dd6001c00480210dda1a8434f86a3040a07f46db8db51b1e055c01d8613008b0f3c13f8da28077055c010800700121b646d486a10d3e19f48d08da31b2a16fc30d8d648043008400480070dd61b64376803b00d6184a01dc6a10d4600241e780448043002401689f5001200b421684191dc1007e004802d000e1a84341867f0d461a9411b8021003e082c66f81fd21720ffc01d406d884236c2021c611008501160168045085a108c76a40459da61094781403b8076008e011913b1b49008e20584191b45008601082370012001c37686eb008a02040118205041e0574758806d1ce23bec341867f0d3e1a9476e85f90bba05b2011c08100420114004802d00de36b40118edc810300840228237001200b4031866300df0024016867d06e5018e00480070dda1bac0ae806300db1b64035c67d08f1018e1078205001200b435086830cfe1a7c35285f900c63b9c756816d0c06024a031c009005a10442078f0280b30f740b64045801200b400386ed0d421a8c3758dd500b2373c1e7861308fe37441c7841307aa01146c14059801200b420e8dda80431a8435180090dda001c37580730042016400e8613079e00b40318421083a3bda031ced1084e3b4a00ec02d0dda1a8435186eb1dba10742158ecd003a369202cc02100e6002401680070dda1a8435186eb1df63b9c30983cf1daa106c7814021801200b401084130047105c77b402180e60084004802d0dda1a8435186eb1df636d4203801d1da900860398009005a1bb435086a30dd6102c2088ed11b5a00761e78111045201140f14017802601fa007c0090d421a8c352802100de003c011806b07aa00740f0801700c601646e7406380121a8c35086eb0dda0bbc016869f04fe1c0448f83a112290166727823d1d09005e00e86a300121a8400b802d000e226444e889503ba224a00ec0070132002401183fb0dd6005c01686ef01ce082c9b540098dda1a1c377869f0d4a1a1402c806d002e377498b80091c623ae403181350039002602c806f0dd61bbc3439317002e01ac202869f0406083c1048e771b6a3a4c6ed80e701860024164807e80ef27dc38389b480b34dc44d1824a800f0164341800704960a241488721018a0282028c69f0d4a29e47e88aa4800f0164341867f00a2025c04f800680a3014402c86ed0d0e1bbc37581f516de3acc22d80172412063a028c0590dda1a0c33f86870dde014405681f51d66065c92f80a107f217e2028c0590d463544016805101ca4e0403b8f0280a31a1c02c81f51d66354400986ed0b4a00b402c86a10dde1a7c351809b0a4604dc1078e3f0b6a0144040837281231a7c32583e31e11016634f8e830d421a94146805900de01ac00b81db1cb63a4c6ed823d06662274450889b0c763c2202cc05901564de202cc059017e0a449bc40598122016434f802b02ae396c1048eb880b3016404884d50dda1bbc37581bd042e20ec0728f030a2e063a062c07f017d0246048829100fe4de405fc28d0d421a7c352801703b64d4c72d40a39b2636942ef8db6812301643438eb280b308140fe8267051a080c148809103f6004c75a8eb900b2005c4d14091852200849bc40598026392475c801701ca14549b680a080831ac41b191ca805b00b43738a6e805b010401680be808329bc3738cc3005b29bc01692d7020100b6001804108da02443818707028e03142d48a6f22e645641ba8b7300b200b40dd8469087e1e143bf80a30fb603ec2e28935182d03160488703028e) (ReplayFast.packedGroup 6 0x2840568127007b01cc741402183b24714037805900d60084056803d0c590086383802080d700746e3802080b3001408a801d00e2005c04780210e0e029c07d862f0aca020c30980531d063b8c0354021803a001408a8053011e009405580b7238a01bc03f80710042005c3f380fb0e2e016203fd1c500de007405b8299015600140478025022a014c31680af140206fc00b82b501f61dfc3f2871700fe02441cf9216812302dc05781bf0121014e162805280e3159c5d381e480a7014c00e80df03b218b40698071007b00f419840918532011a038c05300de4712029c00500e23a0c8e281b30122000c16280c100a5024616280d3255e0294062862d000a024402191c4812302440c18005217a4712048c075019202943168005238a0244060855f00fe025c21e80f3025e05543a987ff1ce60cc2064c0a5019102a605680a90c59032604c80ad0f5a01d400280ab0c5a4714048855f0086030403f83310b5639cc2e99301101610f41c08755178e03ca060c62d000a4714021808d0661025e00291c500861c1c96187c7012e000c93c40a9837e0352052c0a9014a18b474191c501a6024419885ab10fa200c3eb884a815302940028115020a3a0c31691c517d624ec319843d06622b6c2d5882301a61ffc04885c4814b22bc741409781d601fc2ca403189461ac438a40059d0602940548003252e47141458707019e001402587d90fc618b45688789012e371c162801d01a604a40184097a38a00143168097019247ec065829d002e4abc0de81bf01a6292c06081e4814b02a400180b1015649e405280b7012e03248e284a30d62001431680cf0fb248cc068c5ab0661033e8e280970192033c8da80dd255d029605882c501a2009425180af000649e405491c5000a18b400e81bf014a4acc06c84c6815302a405891c5000a18b41d381b3016902a68e2828b000a18b488f800301de005c94b80d3012e02a406440ef873e00146e1812c81bb141c06e40cf819e04da06ac00301410346741809781a204d48e240859e4a412407e904a80fb3c94825810b207d019e04291c4808f2afc198401d803a4712020c0cd0239007602080970039010600180970c5a02840378139037e1eb42b18041069a0cc4023928901aa2d1c06687dd002d011e2b183311402010c00b8b47157e019c33d864303922f1200ec56300820d3402380ef00fa1a6c00e80f320764b1a03ec0ef05f1011e06280470c5a0344064404786621104316804100fa04e426a8bb50fee1ffc38380f1252e02440238e730086113a078c62d037e491473980430515015603f805501e6386c0789178812f010404b413981a6010602091c4826f128c2634135800a18b2096c03b0c590206040803b129d04a605080cf0131049e05080c70131049694f890e80cf01fc033408d8b56034c04880c5011a4aba091c7070049048603f80eb0999047e0018b10823b00c477c813e823710141d5405d880a0172061c405018502fe20280be822f10141f2402d882200b2089c4130059044620f802c821f10ac016410b883200b2084c41d00590416205802c8203109401640ff8a3a00b207ec42d005903ee288802c81f30f7401640f78c1a00b200ec54f003903ce2a9801c81e315f400e40ef827a0072075c559003903a6500802a81cf2ee43838b7e81cb0e8c01640e3886604740164087810e00b2070c1b5214501ce0df8b4700620e7c3c284f3089601cc165824681bf371c05b40d98b8a1f8c33c92a681a347140018e8311a2007406c929701be06cc777828b094a034206fceef05160334067801719b24aba06eccd9002d0366741911f01a602460df81d8804f117422080910039007e452801e80431e043c980268027004c01040678026019a06ac0130209034e0098a3081a3004c0c640c98026071a062c0132559030e0098614817f004c30c40b98026256a05bc01317bd02d60098c36815f004c55240ad80262b7a055c0131925029e0098d368147004c6ae40a180262d8a04dc013147502660098a68812f004c0b48d671b2d0256301802c80274a6c73e8005002501fe255801c80272c7473e911f00250156751801c8027004c16381bf0e3d004e001807f00aa210c3c0880501ca004c36385c30cf20ad494b409380062d42048c241063901062b180411d050206281802c80df33640154031837e0aea004c11f001100960128031135e4564037402598b601bc0128c5722e62de40018b090102189c0488c510e0a313c03088af005a2a5c0df8e810f0a1f6c977804481033b0c6148081004a315c049911f152d024e03786e701223144037807b0b5245cc5bc8e810f0a1dfc3ed8b8f027e12841cf83a70125016600e86e100b1024e70d80b0812301bc96b802518ad009e14e81bd004d02060018b0880df261462c40258e06316a003c007004901b6003895680d7001c7c54063800e0b8202cc00701e5014600387368083001c22c40238d720b62010cb630532303a00ec0a70042303400e92d724c500760108c5f017231946069159000e01440108b7b00062c2c14b80a7003a00b401189b100621dec62680590a2202c4382920f18ba1e344ab804117ad0166028802116f626c462680db003a00b42888c0d016a1b9c04a83dd18c101468b98c0c803b30341ba8c0d00a2007405340518042008c05b805119b2)) (q (ReplayFast.packedGroup 6 0x4c2b0926f006a01ec36c805b0059011601181b3004200a401f802b008a008c0028013009601b43838092809700e40118005007e009c1e78021005200ac022804300c20dac8954049a23e008a01fc8b1004600ac021801300960154019911f0032015c0d9868f009220c424786f30cce061c026827300f2057403088ab0e0e29ea009c03f0136010c5708b190d660244587802b004a01d42d48095002603e42e08e210bc100fe4588b1901222c3c0108029008601540158023007e019c023801900da20c4076805920dd026e01c88b101222c3c05883a7160a06cc0114091800a008a03ac055023d008e010802280a700e40298a4e8047347c00180391272008c0668d0880cf00e405885070049011601c80ff01f62cc2011c023008901767068b2e804f00e40134045800624e201fc00300862b8406d80248047010c01f804500460172022c707007d010601c800e807f008c01f8043171100fe011871100862f2a011c297004600e405880830131008e01c8d091bd61e1c3f08edb00561c4446c40138e0e004a00cc66924ba01fc00c40138026175c0218acc8027000c009863b06ad004e383802b00461c1c02080130bb6177c01f86af052e00ac01287e70b52367c3bf809123e20e7c37c84df09820114058403f8e0e004c2ed809b008218e431986af052e16a441c84a1007e02c49208705153623ec638403f8f020a5c35785a91072024425f84bd1bed004e38380128047009425384a3024202c2009c0410b520a5c357801300ea1e3441c84a100ce02c425180988027010404d85a9052e0b2431d86390d5e18cc1128c89004602c40098c01007e2a82011c02b004a128c41c878d004623ec010896e8137010414b86af010e06fc3c2877f0fb61e2c71285db0df601d2020c63b0e0e010463c409980560092020c7070c7218ec0028c888073004c01c84cc805f00bc0204089805e0222011c02f0045025e01781b6812300bc778408f805e36fa00bc94b002d02360178ede810f00bc7404085805e483a041c02f175901fe934801680fb081c00b407b841e005a03cc20d002d01d601782d480e700bc16b402d800201cc016810f1e4501ce7948113208101be037807180e20424082912e80e344a4016912680df438c7f490af03ce443a031c36f0672018a035c06b00de04240888f6a80df3d9c080913880d744a47b0810f225900be17d8016801b1fd4017835f0546003404e80b080cf004c266406180b21d8c58c405d8e062e12002d2d70009015e0308004808b041c002403f91fa001201cd24f000900ce8e08004803f1af4002401d8d76001200cc00506ea061a005c00506ea0112000c00506ea412c0028019002e0c6c192800305f6007481f801f041a0004218901f020e40e449285bf2092002c008802913ae27bc7118996803f02140028019002e0c6c19280550ae2385c1b7901502e640ca00ec3db00ce005c103820d0002409c80f85dd11821d9c3db9049022e001400b831b064a007a00cc005002e0c6c192801d040e412c81386e72092006481f85dd00f6007e26d80ed20010066002801d00021b9c00b8207204e083480f81a320964cfc00c9043207216fc1c4803f003e1d7c3ac87190236070c22e885f046e057200fc005003a1b9c00b8207204e083480f81a3209600cc18d8325244a41343d8848d0bd640041f3903304ee3eec4284001800a005c1039027041a407c0d180332052412c19291e7000208fc467904d003e482c46f85d71d2a40fa00fc039047e1d7c38d87190ef2070c07b9222803b00140199029002e0c6c1928c21010a10e402b86e700ba15c400e801f013e0982019c00506ea001400b831b064a03b40028017063600cc39490010406409c104901f034626841f38e4b206500ce00b8209203e083c79280331bc6021202ed04b1e4a16ec824808508760ecc0769001020601743988771018602fc2eb865b0f624132033c43900f901663838af680ab1b9c0024053816232446848005001e000c59d8043173a00f426a80b122b2011c4ee80fb0231012e00286e700c9011e00286e700c2019415e4043a2e6001201ec90100570dd4002402781760b6a008c50d0a0e004200ec01f151610ea009c55f04a2001436f808f0de219c400e820f0025007600286f10ce21b7c107801c80434564002401d800a470435d808f0de219a421c848d0ae1005e36f8004802700148e086bb010d0016033802b0e0e004c04c862d002e1eb405c8021000a3a0c8e28259217a010c1e183b10306007401382cf058a0ab405680a900ea1714980880b101a09e43aa877302aa0914338812f043a1bcc8d2402780424714002909b0abe09640098099002e1eb4029808f065214fc198933b00aa009c09881330916427a00ec0d10c59004e00b87ad003a011c0518003009602840098e83007a447c05440478e2600aa010d1c50042000c01592971b8e00ac00b862d018a1c1c07282c5015a04341984021858a007400b8021018900ae16291c50056007405b8005002e03a431680af000649e40df8299016a00f631680050086011a015c017016a4714010c0050c5a010c00b8331011a048200bd1c51d0622bc0018005002e00842b28e830c4e1c7403c886b0736490200bc0d3066200ac00b80210c5a016404d9279018e00f202cc707066200ac00b80210c5a) (q (ReplayFast.packedGroup 5 0x1404080390b52008c05880410166005a002c005007200f2002c00f000e00340008005001e001c04a8001001a00ec04480090045001606680ff052e0012003c039001e003401180010056004c0038025002a1c1c67f85191a4e447c0d98abd0f9a3352003c013001e16a4000800d052e008c01080070a0e128c00880310e0e0072008c023004200044df911f1d3625e2003c0390046004c01986890bae00ac032800d0086008402089dd0022036c88f801900ae06cc0278ab90cce03b40c3804d00f2001c17140138072003c00680210002004c01b8023002a16a414b8021003626fc018801da23e1dfc043896e803700542d486b70e0e128c14b80211d363efc4bc83a7115e274200ac02b00422d2a009c0230056003c00686b70086000400a8013004a1c1c499877f0f16006c13780bd005600840368046803700ac01282970086008403987131a4e447c023806d1f9a2fcc0708d30802b00e4011802b001e00040068297008602c43838cff00a60054046878d0f0222b400bd11f1571005601c84ff00da2bba007c039001a024401080010056003c03b80150026150a00ac1231a55004e35b82970946036c042878d0fce02340c084e0801f01dc01c80670e0e343c2838d2a801b010c04880e70086003401c800f173900362eb800d073e00ec1d3801d002d0036011911f002600cc00f8043004200040068043004225b42838a808027008c02180210bae00040098015115e00741cf800d00362a1a00ec02324de0a4403d8627115e00ac16f843703124cfc14a401580860084000801d001a0e9c00a401d8046006c021911f150d006e01187070086447c53f4017808600565cb870716e9004e01180010042010c01d800d012a006c004400d805e06e44c740098042017a002c03b011d00064588039007e008c002802d079e011401580210002007409580e2800300e40118005007e00b401383cf00420114024802b0086002436c8015001a004c000903d1bae043c7904015807200fc0118005005a0f3c0228049008600546eb808b13f201aa00ac039005600fc00486d9008600b40928023000a009c1e78021008a00a400a806b13f20dac00b8063032e03d40a58a14802b0084015805501ad002601c8023000a00fc0168027079e01140218021001201ec8f3807f0ce21bc401a85a11062012c8ea8069002a4b1c00980712259004e01c803f0046001401683cf00420114021801300ba00342b9404b8072008c01f8005005a0f3c004807f008601ec01088312672479c03e80790092175c44285f900de1a5c0288060806b015449e82dd0ca900b601c8021008a01240158023007e) (ReplayFast.packedGroup 2 0x1800700aa00143838091001a00246b18d55000600040118043001606cc5e084a319da0a5c1d38083012e27f466c8a62801b000c3898006800b000c00240098072344a003c0390162001400080550042010c4db8b81087e0262002c001001a0a5c0078007012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32875 : (runProg 6 (evenMask 217) (s32875,get4 s32875 0) p32875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32875 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R (R Z7048 u74 74) u104 104),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R (R Z4900 u117 117) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1816,(R Z5577 u117 117),Z1816,Z1816⟩,⟨Z2668,Z6192,Z2668,Z2668⟩⟩,⟨⟨Z291,Z4082,(R Z7287 u108 108),Z291⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5213,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1975,(R (R Z5643 u96 96) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z6456,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z554,Z4478,Z7659,Z554⟩,⟨Z1398,(R Z5339 u127 127),Z1398,Z1398⟩,⟨Z2243,Z5766,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6690 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z4787,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u64 Z1626 64),(R Z5438 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2438,(R Z5872 u127 127),Z2438,Z2438⟩,⟨Z3564,(R Z6867 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R (R Z7091 u74 74) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z4964,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1832,(R Z5595 u96 96),Z1832,Z1832⟩,⟨(R (R Z2744 u54 54) u61 61),Z6256,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4252 u127 127),Z7413,(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5243 u96 96) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6516 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z589,Z4594,(R (R Z7764 u108 108) u116 116),Z589⟩,⟨(R u84 Z1435 84),Z5357,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2259,(R Z5795 u127 127),Z2259,Z2259⟩,⟨Z3325,(R Z6740 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z811,Z4818,Z811,Z811⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R (R Z2504 u104 104) u128 128),Z5996,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3620,(R Z6893 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R (R Z7156 u74 74) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5001 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5611 u96 96),Z1879,Z1879⟩,⟨(R (R Z2849 u23 23) u39 39),Z6338,(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩⟩,⟨⟨(R Z436 u74 74),Z4350,Z7568,(R Z436 u74 74)⟩,⟨(R Z1337 u74 74),Z5290,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z646 u79 79),Z4688,(R Z7799 u108 108),(R Z646 u79 79)⟩,⟨Z1496,Z5395,Z1496,Z1496⟩,⟨Z2326,(R Z5831 u127 127),Z2326,Z2326⟩,⟨Z3413,Z6799,Z3413,Z3413⟩⟩,⟨⟨(R Z885 u20 20),Z4839,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1752,(R Z5502 u127 127),Z1752,Z1752⟩,⟨(R (R Z2581 u54 54) u58 58),Z6040,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3666,Z6924,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3996,Z7227,(R u84 Z183 84)⟩,⟨Z1127,Z5049,Z1127,Z1127⟩,⟨Z1928,(R Z5627 u96 96),Z1928,Z1928⟩,⟨(R u64 Z2895 64),Z6404,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z523,(R Z4422 u96 96),Z7602,Z523⟩,⟨Z1375,(R Z5314 u96 96),Z1375,Z1375⟩,⟨Z2212,(R Z5737 u127 127),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6638 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z693,Z4736,(R (R (R Z7844 u104 104) u108 108) u116 116),Z693⟩,⟨(R u15 Z1563 15),(R Z5416 u127 127),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u126 Z2388 126),Z5855,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩,⟨⟨Z915,Z4870,Z915,Z915⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5520 u96 96) u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2634,(R Z6104 u74 74),Z2634,Z2634⟩,⟨Z3713,Z6992,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R Z7060 u74 74),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z4921,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1820,(R Z5582 u117 117),Z1820,Z1820⟩,⟨Z2674,Z6212,Z2674,Z2674⟩⟩,⟨⟨Z296,Z4116,Z7322,Z296⟩,⟨(R u84 Z1215 84),(R Z5222 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2019 71),(R (R Z5647 u96 96) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z558,(R Z4510 u127 127),Z7672,Z558⟩,⟨Z1406,(R Z5343 u96 96),Z1406,Z1406⟩,⟨Z2247,(R Z5773 u127 127),Z2247,Z2247⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6710 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z771,Z4797,Z771,Z771⟩,⟨(R u1 Z1666 1),(R (R Z5442 u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5964,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3570,(R (R Z6876 u104 104) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R (R Z7123 u74 74) u104 104),(R u65 Z33 65)⟩,⟨Z1051,(R Z4980 u96 96),Z1051,Z1051⟩,⟨Z1836,(R Z5599 u96 96),Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z6272,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4274,Z7513,(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z5678,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6532,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4628,(R Z7771 u104 104),(R (R Z596 u74 74) u108 108)⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨Z2263,Z5805,Z2263,Z2263⟩,⟨Z3351,(R (R Z6746 u74 74) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R Z4826 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5486,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R (R Z6897 u74 74) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R (R (R Z7163 u74 74) u104 104) u108 108),(R u65 Z68 65)⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5615 u96 96),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z2858,Z6362,Z2858,Z2858⟩⟩,⟨⟨Z453,Z4364,Z7575,Z453⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5706 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3077 64),(R Z6596 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z652,Z4702,(R (R Z7813 u108 108) u116 116),Z652⟩,⟨(R u126 Z1533 126),Z5401,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,(R Z5836 u127 127),Z2336,Z2336⟩,⟨Z3427,Z6809,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z892 84),Z4847,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,Z5506,Z1756,Z1756⟩,⟨Z2596,Z6060,Z2596,Z2596⟩,⟨Z3675,Z6950,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z189,Z4012,Z7248,Z189⟩,⟨(R u71 Z1163 71),(R Z5056 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5631 u96 96) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6416,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4436 u96 96),(R Z7621 u116 116),(R Z541 u79 79)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨Z2228,(R Z5742 u127 127),Z2228,Z2228⟩,⟨(R u126 Z3199 126),(R Z6648 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z702,(R Z4750 u127 127),Z702,Z702⟩,⟨(R (R Z1600 u79 79) u96 96),Z5421,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2394 126),Z5860,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z6852 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4880,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1792,(R Z5538 u117 117),Z1792,Z1792⟩,⟨Z2655,(R Z6128 u74 74),Z2655,Z2655⟩,⟨Z3719,(R Z7007 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7073 u74 74),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z4937,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,(R Z5587 u96 96),Z1824,Z1824⟩,⟨Z2683,Z6224,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z319 71),(R Z4204 u96 96),Z7331,(R u71 Z319 71)⟩,⟨(R u84 Z1227 84),(R Z5235 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2041,(R (R Z5651 u96 96) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z562,Z4544,Z7734,Z562⟩,⟨(R Z1419 u20 20),(R Z5347 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2251,Z5781,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6723,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z797,Z4801,Z797,Z797⟩,⟨(R u65 Z1694 65),Z5459,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),Z5976,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3585,(R Z6885 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R Z7137 u74 74),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R Z4984 u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1848,(R Z5603 u96 96),Z1848,Z1848⟩,⟨(R Z2821 u117 117),(R Z6286 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z387,(R Z4298 u117 117),Z7539,Z387⟩,⟨Z1290,(R Z5267 u127 127),Z1290,Z1290⟩,⟨(R u121 Z2121 121),Z5691,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z6550 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4644,Z7779,(R u15 Z602 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5373,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2268,(R (R Z5813 u117 117) u127 127),Z2268,Z2268⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R Z4830 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5493 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z6014 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z6903,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7179,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R Z5028 u127 127),Z1110,Z1110⟩,⟨Z1902,(R Z5619 u96 96),Z1902,Z1902⟩,⟨(R (R Z2875 u117 117) u127 127),Z6380,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z461,Z4388,Z7589,Z461⟩,⟨Z1351,Z5304,Z1351,Z1351⟩,⟨(R Z2187 u74 74),(R Z5716 u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u64 Z3090 64),(R Z6610 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z663,(R Z4716 u117 117),(R (R Z7825 u104 104) u116 116),Z663⟩,⟨(R u126 Z1545 126),(R Z5407 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2345,Z5841,Z2345,Z2345⟩,⟨Z3451,Z6819,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z902 84),(R Z4858 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,(R Z5510 u96 96),Z1760,Z1760⟩,⟨(R Z2610 u116 116),Z6074,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3690,Z6956,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4046 u127 127),Z7262,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5199,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,(R Z5635 u96 96),Z1957,Z1957⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6430 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z546,(R Z4452 u96 96),Z7634,Z546⟩,⟨Z1389,Z5324,Z1389,Z1389⟩,⟨Z2234,(R (R Z5749 u117 117) u127 127),Z2234,Z2234⟩,⟨(R u126 Z3207 126),Z6664,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z4774,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5429,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2407,(R Z5864 u117 117),Z2407,Z2407⟩,⟨Z3531,Z6857,Z3531,Z3531⟩⟩,⟨⟨(R u84 Z948 84),Z4886,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,(R Z5550 u127 127),Z1797,Z1797⟩,⟨Z2659,(R Z6158 u74 74),Z2659,Z2659⟩,⟨Z3732,(R Z7020 u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R Z7081 u74 74),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4950,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1828,(R Z5591 u96 96),Z1828,Z1828⟩,⟨(R Z2692 u20 20),Z6240,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R Z7366 u108 108),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5239 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5658,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2962 121),Z6496,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z569,Z4562,Z7753,Z569⟩,⟨(R u84 Z1428 84),(R (R Z5351 u96 96) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,Z5786,Z2255,Z2255⟩,⟨Z3319,(R Z6731 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z806 u79 79),Z4810,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1701 65),Z5464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2474 64),Z5988,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3594,(R Z6889 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R (R Z7147 u74 74) u104 104),(R u1 Z41 1)⟩,⟨Z1077,(R Z4988 u96 96),Z1077,Z1077⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5607 u96 96) u127 127),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2830,Z6308,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R Z4312 u127 127),Z7545,(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5276 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z6562 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,Z4666,(R (R Z7789 u104 104) u116 116),Z631⟩,⟨Z1485,Z5380,Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5822 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6770,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4834 u96 96) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5498 u127 127),Z1746,Z1746⟩,⟨(R Z2556 u117 117),Z6028,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3658,Z6911,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3986,Z7204,(R (R Z163 u3 3) u8 8)⟩,⟨Z1123,(R Z5041 u127 127),Z1123,Z1123⟩,⟨(R Z1922 u117 117),(R Z5623 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2884,Z6392,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z499 15),(R Z4408 u117 117),(R Z7593 u108 108),(R u15 Z499 15)⟩,⟨Z1365,(R Z5308 u117 117),Z1365,Z1365⟩,⟨Z2196,(R Z5731 u127 127),Z2196,Z2196⟩,⟨(R (R Z3119 u116 116) u128 128),Z6628,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4730 u127 127),Z7831,(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,(R Z5411 u127 127),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z5850,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6832,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z906 84),Z4865,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,(R Z5516 u96 96),Z1764,Z1764⟩,⟨Z2619,Z6090,Z2619,Z2619⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4062,(R Z7274 u108 108),(R (R Z269 u5 5) u8 8)⟩,⟨Z1182,Z5206,Z1182,Z1182⟩,⟨(R Z1971 u104 104),(R (R Z5639 u96 96) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6444 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,(R Z4464 u96 96),Z7652,Z550⟩,⟨Z1393,Z5331,Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z5755,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3219 64),(R Z6680 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z4783 u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u64 Z1615 64),(R Z5434 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2422 u39 39),(R Z5868 u127 127),(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3547,Z6863,Z3547,Z3547⟩⟩,⟨⟨Z961,Z4895,Z961,Z961⟩,⟨Z1808,Z5564,Z1808,Z1808⟩,⟨(R Z2663 u116 116),Z6172,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,(R Z7037 u74 74),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R (R Z7049 u74 74) u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),Z4901,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1817,Z5578,Z1817,Z1817⟩,⟨Z2669,Z6196,Z2669,Z2669⟩⟩,⟨⟨Z293,Z4084,(R Z7292 u116 116),Z293⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5218 u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z1976 u104 104),(R Z5644 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2951 121),Z6460,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z555,Z4486,Z7661,Z555⟩,⟨Z1400,(R Z5340 u96 96),Z1400,Z1400⟩,⟨Z2244,(R Z5767 u127 127),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6694 u108 108) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z758,Z4788,Z758,Z758⟩,⟨(R Z1627 u30 30),(R (R Z5439 u96 96) u117 117),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2449 u79 79),Z5954,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3566,Z6868,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R Z7092 u74 74),(R u65 Z30 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z4965 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1833,(R Z5596 u96 96),Z1833,Z1833⟩,⟨(R Z2745 u61 61),Z6260,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4260,(R Z7483 u108 108),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5244 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5670,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6520 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z593 u74 74),Z4604,(R Z7766 u116 116),(R Z593 u74 74)⟩,⟨Z1436,Z5361,Z1436,Z1436⟩,⟨Z2260,Z5796,Z2260,Z2260⟩,⟨Z3326,(R Z6741 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R Z4822 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5480 u127 127),Z1724,Z1724⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z5998,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3632,(R Z6894 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R (R Z7158 u74 74) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5007,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1888,(R Z5612 u96 96),Z1888,Z1888⟩,⟨(R (R Z2850 u23 23) u39 39),(R Z6344 u116 116),(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩⟩,⟨⟨Z443,Z4352,Z7569,Z443⟩,⟨(R Z1338 u74 74),(R Z5291 u127 127),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5701 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6582 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4692 u127 127),(R Z7801 u116 116),(R Z647 u79 79)⟩,⟨Z1497,(R Z5396 u127 127),Z1497,Z1497⟩,⟨Z2330,(R Z5832 u117 117),Z2330,Z2330⟩,⟨Z3415,(R Z6802 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z887 u20 20),Z4840,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,(R Z5503 u117 117),Z1753,Z1753⟩,⟨(R (R Z2582 u54 54) u58 58),Z6044,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3671,Z6937,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4000 u96 96),Z7229,(R u84 Z184 84)⟩,⟨Z1128,(R Z5050 u127 127),Z1128,Z1128⟩,⟨Z1931,(R (R Z5628 u96 96) u117 117),Z1931,Z1931⟩,⟨(R u64 Z2896 64),Z6408,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z529,(R Z4424 u96 96),(R Z7603 u116 116),Z529⟩,⟨Z1378,Z5316,Z1378,Z1378⟩,⟨Z2213,Z5738,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6640 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z699 u74 74),(R Z4738 u96 96),(R Z7852 u116 116),(R Z699 u74 74)⟩,⟨Z1566,(R Z5417 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R Z5856 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨Z917,Z4873,Z917,Z917⟩,⟨(R Z1789 u3 3),Z5530,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2637,(R Z6108 u74 74),Z2637,Z2637⟩,⟨Z3715,(R Z6999 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3782,(R (R Z7064 u74 74) u108 108),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1008 84),(R Z4924 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,(R (R Z5583 u117 117) u127 127),Z1821,Z1821⟩,⟨Z2677,(R Z6214 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z297,(R Z4120 u127 127),Z7323,Z297⟩,⟨(R u84 Z1220 84),Z5227,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z559,Z4524,Z7688,Z559⟩,⟨Z1407,(R Z5344 u96 96),Z1407,Z1407⟩,⟨Z2248,Z5774,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6712 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z774,(R Z4798 u127 127),Z774,Z774⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5968,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3572,(R Z6878 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R Z7128 u74 74),(R u65 Z34 65)⟩,⟨Z1054,(R Z4981 u96 96),Z1054,Z1054⟩,⟨Z1837,(R Z5600 u96 96),Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z6276 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4276,(R Z7529 u116 116),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z5679 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6536,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4632,(R Z7772 u108 108),(R Z597 u108 108)⟩,⟨Z1461,Z5367,Z1461,Z1461⟩,⟨Z2264,(R Z5806 u127 127),Z2264,Z2264⟩,⟨Z3352,Z6749,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R Z4827 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5487 u127 127),Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6008,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z6898 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R (R (R Z7165 u74 74) u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1104,Z5018,Z1104,Z1104⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5616 u96 96) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6364,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z454,(R Z4368 u127 127),Z7577,Z454⟩,⟨Z1346,Z5301,Z1346,Z1346⟩,⟨(R Z2183 u108 108),(R Z5707 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3078 64),Z6600,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z653,Z4704,(R Z7821 u116 116),Z653⟩,⟨(R u126 Z1535 126),(R Z5402 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z5837 u127 127),Z2339,Z2339⟩,⟨Z3430,Z6811,Z3430,Z3430⟩⟩,⟨⟨(R u84 Z894 84),(R Z4848 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R Z5507 u127 127),Z1757,Z1757⟩,⟨Z2605,Z6066,Z2605,Z2605⟩,⟨Z3677,Z6951,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4014,(R Z7253 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5193,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5632 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6422,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z543,(R Z4440 u96 96),Z7622,Z543⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨(R u126 Z3204 126),Z6650,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u74 74),Z4768,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5422,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2401,(R Z5861 u127 127),Z2401,Z2401⟩,⟨Z3519,(R Z6854 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z4881,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1793,(R Z5541 u127 127),Z1793,Z1793⟩,⟨Z2656,(R Z6134 u74 74),Z2656,Z2656⟩,⟨Z3722,Z7010,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7074 u74 74),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4939 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,(R Z5588 u96 96),Z1825,Z1825⟩,⟨(R Z2689 u20 20),(R Z6228 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4216,Z7353,(R u71 Z321 71)⟩,⟨(R Z1232 u96 96),(R Z5236 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2042,(R (R Z5652 u96 96) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2959 121),(R Z6486 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z563,Z4548,(R Z7737 u108 108),Z563⟩,⟨(R u84 Z1422 84),(R (R Z5348 u96 96) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,(R Z5782 u127 127),Z2252,Z2252⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6724,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z799,Z4803,Z799,Z799⟩,⟨(R u65 Z1695 65),(R Z5460 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨Z3589,(R Z6886 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R (R Z7140 u74 74) u104 104),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R Z4985 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5604 u96 96) u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2825,(R Z6288 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4304,(R Z7541 u104 104),(R u1 Z389 1)⟩,⟨Z1302,Z5268,Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z5692 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z6552 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z609,(R Z4648 u127 127),(R Z7780 u116 116),Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5375,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3359,Z6758,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4831 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5495 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6020,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z6905,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7192,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨Z1919,(R Z5620 u96 96),Z1919,Z1919⟩,⟨(R Z2876 u127 127),(R Z6382 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z462,Z4392,Z7590,Z462⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u108 108),Z5718,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3091,(R Z6614 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4720 u117 117) u127 127),(R Z7827 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5408 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2346,(R Z5842 u127 127),Z2346,Z2346⟩,⟨Z3454,Z6820,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z903 84),Z4859,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,(R Z5511 u96 96),Z1761,Z1761⟩,⟨Z2611,Z6076,Z2611,Z2611⟩,⟨Z3691,Z6961,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z247,(R Z4048 u127 127),Z7266,Z247⟩,⟨(R u71 Z1172 71),Z5200,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1959,(R Z5636 u96 96),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6432 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,(R (R Z4456 u96 96) u117 117),Z7643,Z547⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨Z2235,Z5750,Z2235,Z2235⟩,⟨(R u126 Z3208 126),(R Z6668 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z4775,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1611,(R Z5431 u96 96),Z1611,Z1611⟩,⟨(R u15 Z2411 15),(R (R Z5865 u117 117) u127 127),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3534,(R Z6858 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z950 84),Z4887,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,(R Z5558 u127 127),Z1799,Z1799⟩,⟨(R Z2660 u116 116),(R (R Z6162 u74 74) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7023 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7086 u74 74),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4951 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1829,(R Z5592 u96 96),Z1829,Z1829⟩,⟨Z2735,Z6244,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z4236,(R Z7368 u116 116),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5240 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5660,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2963 121),Z6500,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,Z4582,(R Z7757 u116 116),Z577⟩,⟨(R u84 Z1429 84),Z5352,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,(R Z5787 u127 127),Z2256,Z2256⟩,⟨Z3320,(R Z6732 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4811,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1703 65),Z5471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z5990,Z2484,Z2484⟩,⟨Z3595,(R Z6890 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z7149 u74 74),(R u1 Z42 1)⟩,⟨Z1079,(R Z4989 u96 96),Z1079,Z1079⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5608 u96 96),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2836,Z6316,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),Z4316,(R Z7548 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5283,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,(R Z5697 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6568,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4668,(R Z7791 u108 108),Z632⟩,⟨Z1487,(R Z5381 u127 127),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z5826,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z6772,Z3378,Z3378⟩⟩,⟨⟨Z859,(R Z4835 u96 96),Z859,Z859⟩,⟨Z1749,(R Z5499 u117 117),Z1749,Z1749⟩,⟨Z2560,(R Z6030 u74 74),Z2560,Z2560⟩,⟨Z3661,(R Z6912 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3988,Z7217,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1124,Z5045,Z1124,Z1124⟩,⟨(R Z1923 u117 117),(R (R Z5624 u96 96) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2885,(R Z6394 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z503,Z4412,Z7594,Z503⟩,⟨Z1370,(R (R Z5309 u117 117) u127 127),Z1370,Z1370⟩,⟨Z2198,Z5732,Z2198,Z2198⟩,⟨(R (R Z3120 u108 108) u128 128),Z6632,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z680,(R Z4732 u127 127),(R (R Z7833 u104 104) u108 108),Z680⟩,⟨(R u15 Z1556 15),(R Z5413 u117 117),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u126 Z2382 126),(R Z5851 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z6839,Z3491,Z3491⟩⟩,⟨⟨Z908,Z4866,Z908,Z908⟩,⟨Z1765,(R (R Z5517 u96 96) u117 117),Z1765,Z1765⟩,⟨Z2620,(R Z6094 u116 116),Z2620,Z2620⟩,⟨Z3708,(R Z6978 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4064,(R Z7278 u104 104),(R (R Z270 u5 5) u8 8)⟩,⟨Z1197,(R Z5207 u127 127),Z1197,Z1197⟩,⟨(R Z1972 u104 104),(R Z5640 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z6446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R (R Z4468 u96 96) u127 127),Z7653,Z551⟩,⟨Z1394,Z5332,Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z5758,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3220 64),(R (R Z6682 u104 104) u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z4784,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u64 Z1616 64),(R Z5435 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2428,(R Z5869 u117 117),Z2428,Z2428⟩,⟨Z3550,(R Z6864 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z969,Z4896,Z969,Z969⟩,⟨Z1813,(R Z5565 u127 127),Z1813,Z1813⟩,⟨(R Z2664 u116 116),Z6176,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,(R Z7038 u74 74),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7053 u74 74),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R Z4902 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,(R Z5580 u127 127),Z1818,Z1818⟩,⟨Z2671,Z6200,Z2671,Z2671⟩⟩,⟨⟨Z294,Z4100,Z7298,Z294⟩,⟨(R u84 Z1209 84),Z5220,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R Z5645 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6462,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z556,Z4506,Z7666,Z556⟩,⟨Z1401,(R Z5341 u96 96),Z1401,Z1401⟩,⟨Z2245,Z5771,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6700 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u15 Z759 15),Z4792,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1659,(R Z5440 u96 96),Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),Z5956,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3568,(R Z6869 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7097 u74 74),(R u65 Z31 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z4966 u96 96),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1834,(R (R Z5597 u96 96) u127 127),Z1834,Z1834⟩,⟨(R u126 Z2809 126),Z6264,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4264 u96 96),Z7491,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5245 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5671 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6524,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4616,(R Z7768 u116 116),(R (R Z594 u74 74) u108 108)⟩,⟨(R u84 Z1440 84),(R Z5362 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2261,Z5800,Z2261,Z2261⟩,⟨Z3337,(R (R Z6743 u74 74) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),Z4824,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5483,Z1726,Z1726⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6002,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3633,(R Z6895 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R (R Z7159 u74 74) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5010,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5613 u96 96) u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2851 u23 23) u39 39),Z6348,(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩⟩,⟨⟨Z450,(R Z4356 u117 117),Z7571,Z450⟩,⟨(R Z1339 u74 74),Z5296,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5703 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z6584 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4696 u117 117),(R (R Z7808 u104 104) u108 108),(R Z649 u79 79)⟩,⟨Z1498,Z5397,Z1498,Z1498⟩,⟨Z2332,(R Z5833 u117 117),Z2332,Z2332⟩,⟨Z3420,Z6806,Z3420,Z3420⟩⟩,⟨⟨(R Z888 u20 20),Z4841,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1754,(R Z5504 u117 117),Z1754,Z1754⟩,⟨(R (R Z2585 u54 54) u58 58),Z6052,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,Z6938,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4002,Z7232,(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),(R (R Z5053 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,(R Z5629 u96 96),Z1937,Z1937⟩,⟨Z2897,Z6410,Z2897,Z2897⟩⟩,⟨⟨Z535,(R Z4432 u96 96),Z7612,Z535⟩,⟨Z1379,Z5317,Z1379,Z1379⟩,⟨Z2214,(R Z5739 u117 117),Z2214,Z2214⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z700 u74 74),Z4748,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u15 Z1569 15),(R Z5418 u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u126 Z2391 126),(R Z5858 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4874,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5534,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2651,(R Z6112 u74 74),Z2651,Z2651⟩,⟨Z3716,Z7001,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R Z7067 u74 74),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z4927,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5585 u127 127),Z1822,Z1822⟩,⟨Z2678,(R Z6216 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z298,Z4196,Z7325,Z298⟩,⟨(R u84 Z1221 84),(R Z5231 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2022 71),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z6476 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z560,Z4532,(R Z7701 u108 108),Z560⟩,⟨Z1410,(R Z5345 u96 96),Z1410,Z1410⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6713 u74 74),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z777,Z4799,Z777,Z777⟩,⟨(R u65 Z1689 65),(R Z5453 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z5972,Z2454,Z2454⟩,⟨Z3574,(R (R Z6879 u108 108) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3821,(R (R Z7133 u74 74) u108 108),Z35⟩,⟨Z1070,(R Z4982 u96 96),Z1070,Z1070⟩,⟨Z1838,(R Z5601 u96 96),Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z6280 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4278,Z7531,(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5257 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z5685,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6542,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4636 u117 117),(R Z7774 u116 116),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5371,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2266,Z5809,Z2266,Z2266⟩,⟨Z3353,Z6754,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z4828 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z5488,Z1736,Z1736⟩,⟨(R u57 Z2518 57),(R Z6010 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R (R Z6899 u74 74) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R (R Z7166 u74 74) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5019,Z1105,Z1105⟩,⟨Z1898,(R Z5617 u96 96),Z1898,Z1898⟩,⟨(R (R Z2873 u117 117) u127 127),Z6368,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z456,(R Z4372 u96 96),Z7578,Z456⟩,⟨Z1347,(R Z5302 u127 127),Z1347,Z1347⟩,⟨(R (R Z2185 u74 74) u108 108),Z5712,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u64 Z3088 64),Z6602,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z654,(R Z4708 u127 127),Z7822,Z654⟩,⟨(R u126 Z1536 126),(R Z5404 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2342,Z5838,Z2342,Z2342⟩,⟨Z3433,Z6812,Z3433,Z3433⟩⟩,⟨⟨Z899,Z4856,Z899,Z899⟩,⟨Z1758,(R Z5508 u127 127),Z1758,Z1758⟩,⟨(R Z2607 u116 116),Z6068,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3679,Z6952,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4022,(R Z7255 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5195 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,(R Z5633 u96 96),Z1955,Z1955⟩,⟨(R (R Z2928 u104 104) u128 128),Z6424,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4442 u96 96),(R Z7627 u108 108),(R Z544 u79 79)⟩,⟨Z1386,Z5322,Z1386,Z1386⟩,⟨Z2232,(R Z5746 u127 127),Z2232,Z2232⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z704 u74 74),Z4769,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5423,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2402,(R Z5862 u127 127),Z2402,Z2402⟩,⟨Z3521,Z6855,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z945 84),(R Z4882 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z5545,Z1794,Z1794⟩,⟨Z2657,(R Z6136 u74 74),Z2657,Z2657⟩,⟨Z3727,(R Z7012 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R (R Z7077 u74 74) u104 104),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4941,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1826,(R Z5589 u96 96),Z1826,Z1826⟩,⟨(R Z2690 u20 20),Z6232,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4220,(R Z7358 u108 108),(R u71 Z322 71)⟩,⟨Z1235,(R Z5237 u96 96),Z1235,Z1235⟩,⟨Z2044,Z5653,Z2044,Z2044⟩,⟨(R u121 Z2960 121),(R Z6488 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z564,(R Z4552 u127 127),Z7738,Z564⟩,⟨Z1423,(R Z5349 u96 96),Z1423,Z1423⟩,⟨Z2253,(R Z5784 u117 117),Z2253,Z2253⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩,⟨⟨Z802,Z4804,Z802,Z802⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z5982,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3591,(R Z6887 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7145 u74 74),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R Z4986 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5605 u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2826,Z6292,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4306,Z7543,(R u1 Z392 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5271,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z6554 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4656,(R Z7783 u108 108),(R u15 Z615 15)⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨Z2310,(R Z5815 u127 127),Z2310,Z2310⟩,⟨Z3372,(R Z6760 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),(R Z4832 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5496,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6022 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z6906,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3976,(R Z7198 u108 108),Z141⟩,⟨Z1119,(R Z5035 u127 127),Z1119,Z1119⟩,⟨(R Z1920 u117 117),(R (R Z5621 u96 96) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6386 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z464,Z4396,Z7591,Z464⟩,⟨Z1363,(R Z5306 u127 127),Z1363,Z1363⟩,⟨Z2189,(R Z5724 u127 127),Z2189,Z2189⟩,⟨(R Z3095 u58 58),(R Z6622 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4724,(R (R Z7828 u108 108) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),Z5409,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2347,(R Z5846 u127 127),Z2347,Z2347⟩,⟨Z3456,Z6822,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z904 84),Z4861,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,(R Z5512 u96 96),Z1762,Z1762⟩,⟨(R Z2612 u116 116),(R Z6082 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3694,Z6973,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z267,Z4058,(R Z7267 u104 104),Z267⟩,⟨(R u71 Z1174 71),Z5201,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1960,(R (R Z5637 u96 96) u127 127),Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,(R Z4460 u96 96),(R Z7648 u108 108),Z548⟩,⟨Z1391,(R Z5326 u127 127),Z1391,Z1391⟩,⟨(R Z2236 u108 108),(R Z5752 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3209 126),Z6672,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z4776,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1612,(R Z5432 u96 96),Z1612,Z1612⟩,⟨Z2413,Z5866,Z2413,Z2413⟩,⟨Z3545,(R Z6859 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z952 84),(R Z4888 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,(R Z5562 u117 117),Z1803,Z1803⟩,⟨(R Z2661 u116 116),(R (R Z6164 u74 74) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,(R Z7025 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7088 u74 74),(R u65 Z27 65)⟩,⟨Z1023,(R Z4953 u96 96),Z1023,Z1023⟩,⟨Z1830,(R Z5593 u96 96),Z1830,Z1830⟩,⟨(R (R Z2740 u54 54) u61 61),Z6248,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),Z7369,(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),(R Z5241 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5661,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2964 121),Z6508,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z578,Z4584,(R (R Z7761 u104 104) u116 116),Z578⟩,⟨Z1430,Z5353,Z1430,Z1430⟩,⟨Z2257,(R Z5788 u127 127),Z2257,Z2257⟩,⟨Z3322,(R Z6733 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4812 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1704 65),(R Z5472 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z5992,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3613,(R Z6891 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R (R Z7150 u74 74) u116 116),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z4990 u96 96) u127 127),Z1082,Z1082⟩,⟨Z1871,(R Z5609 u96 96),Z1871,Z1871⟩,⟨(R Z2847 u23 23),Z6328,(R Z2847 u23 23),(R Z2847 u23 23)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4320 u96 96),(R Z7553 u108 108),(R u65 Z430 65)⟩,⟨Z1319,(R Z5284 u127 127),Z1319,Z1319⟩,⟨Z2140,(R Z5698 u117 117),Z2140,Z2140⟩,⟨(R u121 Z3047 121),Z6572,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z635,(R Z4670 u127 127),Z7795,Z635⟩,⟨Z1490,Z5388,Z1490,Z1490⟩,⟨Z2323,(R Z5828 u117 117),Z2323,Z2323⟩,⟨Z3380,Z6783,Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z4836 u96 96),Z864,Z864⟩,⟨Z1750,Z5500,Z1750,Z1750⟩,⟨Z2563,(R Z6032 u74 74),Z2563,Z2563⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z3990,(R Z7223 u108 108),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1125,(R Z5046 u127 127),Z1125,Z1125⟩,⟨Z1924,(R Z5625 u96 96),Z1924,Z1924⟩,⟨(R u64 Z2887 64),(R Z6396 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z517 u3 3),Z4416,(R Z7595 u116 116),(R Z517 u3 3)⟩,⟨Z1372,(R Z5311 u127 127),Z1372,Z1372⟩,⟨Z2207,(R Z5734 u117 117),Z2207,Z2207⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6634 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z681,Z4734,Z7841,Z681⟩,⟨Z1557,(R (R Z5414 u117 117) u127 127),Z1557,Z1557⟩,⟨(R u126 Z2384 126),(R Z5852 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R Z6844 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z909,(R Z4867 u127 127),Z909,Z909⟩,⟨Z1773,(R Z5518 u96 96),Z1773,Z1773⟩,⟨Z2623,(R Z6096 u116 116),Z2623,Z2623⟩,⟨Z3710,(R Z6980 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z288,Z4068,(R (R Z7283 u104 104) u108 108),Z288⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5208,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z1973 u104 104),(R Z5641 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z552,Z4472,Z7654,Z552⟩,⟨Z1395,(R Z5336 u117 117),Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z5759,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3221 64),(R (R Z6684 u104 104) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z4785,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1623,(R Z5436 u96 96),Z1623,Z1623⟩,⟨Z2429,(R (R Z5870 u117 117) u127 127),Z2429,Z2429⟩,⟨Z3551,(R Z6865 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u84 Z997 84),(R Z4897 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,(R Z5573 u117 117),Z1814,Z1814⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3750,(R Z7043 u74 74),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7059 u74 74),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),(R Z4903 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R Z5581 u117 117),Z1819,Z1819⟩,⟨Z2672,Z6208,Z2672,Z2672⟩⟩,⟨⟨Z295,Z4104,Z7299,Z295⟩,⟨Z1212,(R Z5221 u127 127),Z1212,Z1212⟩,⟨(R u71 Z2018 71),(R (R Z5646 u96 96) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z557,Z4508,Z7667,Z557⟩,⟨Z1404,(R Z5342 u96 96),Z1404,Z1404⟩,⟨Z2246,Z5772,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6708,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z770,Z4796,Z770,Z770⟩,⟨(R u1 Z1663 1),(R Z5441 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5962,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3569,(R (R Z6874 u104 104) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R (R Z7102 u74 74) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z4979 u96 96),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1835,(R Z5598 u96 96),Z1835,Z1835⟩,⟨(R u126 Z2812 126),Z6268,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4266,Z7503,(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R Z5246 u96 96) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z5673,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z6528 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4620 u127 127),Z7769,(R (R Z595 u74 74) u108 108)⟩,⟨(R Z1443 u96 96),Z5363,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2262,(R Z5801 u127 127),Z2262,Z2262⟩,⟨Z3341,(R (R Z6744 u74 74) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R Z4825 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5485,Z1729,Z1729⟩,⟨Z2507,Z6004,Z2507,Z2507⟩,⟨Z3635,(R (R Z6896 u74 74) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R (R Z7161 u74 74) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5011 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5614 u96 96),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2857,Z6356,Z2857,Z2857⟩⟩,⟨⟨Z452,Z4360,Z7572,Z452⟩,⟨(R Z1340 u74 74),(R Z5297 u127 127),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5705,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z6592,Z3071,Z3071⟩⟩,⟨⟨(R Z651 u79 79),Z4700,(R (R Z7810 u104 104) u116 116),(R Z651 u79 79)⟩,⟨Z1499,Z5398,Z1499,Z1499⟩,⟨Z2334,(R (R Z5834 u117 117) u127 127),Z2334,Z2334⟩,⟨Z3422,Z6808,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z891 84),Z4842,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,(R (R Z5505 u117 117) u127 127),Z1755,Z1755⟩,⟨(R (R Z2586 u54 54) u58 58),Z6056,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3674,(R Z6944 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4010,Z7238,(R u84 Z187 84)⟩,⟨(R u71 Z1161 71),(R Z5055 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5630 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2908,Z6412,Z2908,Z2908⟩⟩,⟨⟨(R Z540 u79 79),(R Z4434 u96 96),Z7615,(R Z540 u79 79)⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,⟨Z2226,Z5741,Z2226,Z2226⟩,⟨(R u126 Z3198 126),(R Z6646 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z701 u74 74),Z4749,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1590,Z5420,Z1590,Z1590⟩,⟨(R u126 Z2393 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z6851 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4875 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5537,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2652,(R Z6124 u74 74),Z2652,Z2652⟩,⟨Z3718,(R Z7005 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R Z7072 u74 74),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),(R Z4936 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,(R Z5586 u127 127),Z1823,Z1823⟩,⟨Z2680,(R Z6220 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),Z4200,Z7329,(R u71 Z318 71)⟩,⟨Z1224,(R Z5234 u127 127),Z1224,Z1224⟩,⟨(R u71 Z2023 71),(R Z5650 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6480 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z561,Z4536,(R Z7703 u116 116),Z561⟩,⟨Z1413,(R Z5346 u96 96),Z1413,Z1413⟩,⟨Z2250,(R Z5778 u127 127),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6721,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z795,(R Z4800 u96 96),Z795,Z795⟩,⟨(R u65 Z1692 65),Z5457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z5974,Z2459,Z2459⟩,⟨Z3575,(R Z6884 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R (R Z7135 u74 74) u116 116),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z4983 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1842,(R Z5602 u96 96),Z1842,Z1842⟩,⟨(R u126 Z2818 126),Z6284,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4290,(R Z7537 u116 116),(R Z386 u104 104)⟩,⟨(R u121 Z1280 121),Z5261,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z5690,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6548,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4640,(R Z7777 u104 104),Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5372 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2267,(R Z5810 u127 127),Z2267,Z2267⟩,⟨Z3355,Z6755,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z847 65),(R Z4829 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1738,Z5492,Z1738,Z1738⟩,⟨(R u121 Z2535 121),(R Z6012 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z6900 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7173,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5020 u127 127),Z1108,Z1108⟩,⟨Z1899,(R Z5618 u96 96),Z1899,Z1899⟩,⟨(R Z2874 u117 117),Z6370,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z459,Z4380,Z7588,Z459⟩,⟨Z1349,(R Z5303 u117 117),Z1349,Z1349⟩,⟨(R (R Z2186 u74 74) u108 108),Z5715,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u64 Z3089 64),Z6608,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z657,(R Z4712 u117 117),(R (R Z7823 u104 104) u108 108),Z657⟩,⟨(R u126 Z1544 126),Z5405,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2344,(R Z5839 u117 117),Z2344,Z2344⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z901 84),Z4857,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,(R Z5509 u96 96),Z1759,Z1759⟩,⟨(R Z2608 u116 116),Z6070,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3689,(R Z6955 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4044,(R Z7261 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5198,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1956,(R (R Z5634 u96 96) u117 117),Z1956,Z1956⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6428,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4448 u96 96),Z7631,(R Z545 u79 79)⟩,⟨Z1388,(R Z5323 u117 117),Z1388,Z1388⟩,⟨Z2233,(R Z5748 u117 117),Z2233,Z2233⟩,⟨(R u126 Z3206 126),(R Z6656 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z4771 u96 96),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5427 u117 117),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2404,(R Z5863 u117 117),Z2404,Z2404⟩,⟨Z3527,Z6856,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z947 84),Z4883,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1796,Z5549,Z1796,Z1796⟩,⟨Z2658,(R Z6148 u74 74),Z2658,Z2658⟩,⟨Z3729,Z7015,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R Z7078 u74 74) u108 108),(R u65 Z24 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4949,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1827,(R Z5590 u96 96),Z1827,Z1827⟩,⟨(R Z2691 u20 20),Z6236,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,Z7363,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5238 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,Z5656,Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6492,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z566,Z4554,(R Z7752 u116 116),Z566⟩,⟨Z1424,(R Z5350 u96 96),Z1424,Z1424⟩,⟨Z2254,(R (R Z5785 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3318,(R Z6726 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4807,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5463 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z5984,Z2472,Z2472⟩,⟨Z3593,(R Z6888 u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R Z7146 u74 74),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z4987 u96 96) u117 117),Z1076,Z1076⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5606 u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2827,Z6304,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),Z4308,(R Z7544 u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5275,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5695,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6560,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z624 u5 5),Z4664,(R (R Z7787 u104 104) u108 108),(R Z624 u5 5)⟩,⟨Z1479,Z5379,Z1479,Z1479⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5816 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z6761,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R Z4833 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5497,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z6909,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3984,Z7203,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R Z1921 u117 117),(R Z5622 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2878,Z6390,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4404,(R Z7592 u104 104),Z493⟩,⟨Z1364,(R Z5307 u117 117),Z1364,Z1364⟩,⟨Z2194,Z5730,Z2194,Z2194⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6624 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4728 u127 127),(R Z7830 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,Z6829,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z905 84),Z4862,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R Z5513 u96 96),Z1763,Z1763⟩,⟨Z2613,(R Z6084 u104 104),Z2613,Z2613⟩,⟨Z3696,Z6975,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4060,(R Z7268 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨(R u71 Z1175 71),(R Z5204 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1969,(R Z5638 u96 96),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6442 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z549,(R Z4462 u96 96),(R Z7650 u116 116),Z549⟩,⟨Z1392,(R Z5327 u96 96),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z5754,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6674 u104 104) u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z4782,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1614,(R Z5433 u96 96),Z1614,Z1614⟩,⟨(R u15 Z2417 15),(R Z5867 u127 127),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3546,(R Z6861 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z958,(R Z4893 u127 127),Z958,Z958⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨(R Z2662 u116 116),(R Z6168 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R (R Z7032 u108 108) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R (R Z7090 u74 74) u104 104),(R u65 Z28 65)⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨Z1831,(R (R Z5594 u96 96) u117 117),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),Z6252,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,Z7377,(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z5242 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u8 8),Z5663,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6512,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z580,(R Z4588 u127 127),(R Z7763 u108 108),Z580⟩,⟨(R u84 Z1434 84),Z5356,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2258,Z5793,Z2258,Z2258⟩,⟨Z3324,(R Z6738 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4813 u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R (R Z2503 u108 108) u128 128),Z5994,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3614,(R Z6892 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R (R Z7153 u74 74) u104 104),(R u1 Z45 1)⟩,⟨Z1088,Z5000,Z1088,Z1088⟩,⟨Z1876,(R Z5610 u96 96),Z1876,Z1876⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6334 u108 108),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R (R Z7557 u104 104) u108 108),(R u65 Z431 65)⟩,⟨Z1336,Z5289,Z1336,Z1336⟩,⟨Z2145,Z5699,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z6576,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,(R Z4680 u117 117),(R Z7798 u104 104),Z644⟩,⟨Z1495,Z5392,Z1495,Z1495⟩,⟨Z2325,Z5829,Z2325,Z2325⟩,⟨Z3412,(R Z6789 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z882,(R (R Z4837 u96 96) u127 127),Z882,Z882⟩,⟨Z1751,Z5501,Z1751,Z1751⟩,⟨Z2576,Z6036,Z2576,Z2576⟩,⟨Z3665,Z6923,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3992,Z7226,(R u84 Z181 84)⟩,⟨Z1126,Z5048,Z1126,Z1126⟩,⟨Z1925,(R Z5626 u96 96),Z1925,Z1925⟩,⟨Z2888,Z6400,Z2888,Z2888⟩⟩,⟨⟨Z522,(R Z4420 u127 127),Z7596,Z522⟩,⟨Z1373,(R Z5312 u127 127),Z1373,Z1373⟩,⟨Z2210,Z5736,Z2210,Z2210⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6636 u104 104),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z692,Z4735,(R Z7842 u116 116),Z692⟩,⟨Z1560,Z5415,Z1560,Z1560⟩,⟨(R u126 Z2386 126),Z5854,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R Z6846 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z910,Z4869,Z910,Z910⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5519 u96 96),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2632,Z6100,Z2632,Z2632⟩,⟨Z3712,Z6983,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z289,(R Z4072 u96 96),(R Z7284 u104 104),Z289⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5209 u96 96),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z1974 u104 104),(R (R Z5642 u96 96) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),Z6452,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z553,Z4474,(R Z7656 u108 108),Z553⟩,⟨Z1397,Z5338,Z1397,Z1397⟩,⟨Z2241,(R Z5760 u127 127),Z2241,Z2241⟩,⟨Z3231,(R Z6688 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z4786 u96 96),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u64 Z1625 64),(R Z5437 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2432,(R (R Z5871 u117 117) u127 127),Z2432,Z2432⟩,⟨Z3563,Z6866,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z998 84),(R Z4899 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨Z2667,Z6188,Z2667,Z2667⟩,⟨Z3756,(R Z7044 u74 74),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32875 ok32875)
