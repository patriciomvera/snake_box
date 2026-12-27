import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s28134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 29139809902597) (lf 1053952271081717832) (lf 29139809902597) (lf 29139809902597)) (node (lf 13758980291) (lf 7305631313796454940698) (lf 13758980291) (lf 13758980291)) (lf 140203773485263)) (node (node (lf 10537279629) (lf 139646433148939) (lf 10537279629) (lf 10537279629)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 8191327237512327004198) (lf 51133264076869) (lf 51133264076869)) (lf 1007675)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1103512761730449446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 17248755921) (lf 3227925)) (node (node (lf 846764701413228684) (lf 1144026463994478644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 42336097181763) (lf 675616914483101708) (lf 42336097181763) (lf 42336097181763)) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 1138823) (lf 126453166161960) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 9150539935839179931724) (lf 2751782949) (lf 2751782949)) (node (lf 129756332400842) (lf 7305703374689027883040) (lf 129756332400842) (lf 129756332400842)) (lf 1007667)) (node (node (lf 9961593105864873607178) (lf 837755296490520604) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11215908654132681310224) (lf 1103473178103300116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 7969930285327948841008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902398014)) (node (node (lf 152837887868951) (lf 954868679756480552) (lf 152837887868951) (lf 152837887868951)) (node (lf 12685107357) (lf 1103512762401538096) (lf 12685107357) (lf 12685107357)) (lf 15772459235) (lf 3277089)) (node (node (lf 12819112095) (lf 16643981364) (lf 12819112095) (lf 12819112095)) (node (lf 56630687883331) (lf 1044912086343778316) (lf 56630687883331) (lf 56630687883331)) (lf 1117020816129425608) (lf 3178841))) (node (node (node (lf 1409392645) (lf 1138740) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 1026937269984608340) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 828753601907441700) (lf 14027448523) (lf 14027448523)) (lf 2007157)) (node (node (lf 1187857) (lf 7822257242551085383708) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1103503964563554326) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 972881979022803006) (lf 1777865) (lf 1777865)) (lf 2105537)) (node (node (lf 118759605059732) (lf 1053958868151468072) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819325103) (lf 134705744511044) (lf 12819325103) (lf 12819325103)) (lf 107598678076773038304034852) (lf 3309873)) (node (node (lf 1297071879269613584) (lf 12482953274) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 44535120453701) (lf 891794094777991188) (lf 44535120453701) (lf 44535120453701)) (lf 131407546245323) (lf 3359083))) (node (node (node (lf 145140367032324) (lf 13422911560) (lf 145140367032324) (lf 145140367032324)) (node (lf 12684927117) (lf 1035953265466703958) (lf 12684927117) (lf 12684927117)) (node (lf 14027432137) (lf 891813892429758502) (lf 14027432137) (lf 14027432137)) (lf 2040055)) (node (node (lf 14027202705) (lf 9150503880653881835548) (lf 14027202705) (lf 14027202705)) (node (lf 12819259543) (lf 1103492970386636836) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 8191327260602071187536) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 18143888236557) (lf 864793387331960884) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 5682263784414951669772) (lf 141300197695665) (lf 141300197695665)) (lf 135805726957799) (lf 3350935)) (node (node (lf 2886000675) (lf 12885606464) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 747680006079299606) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726093) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 85765396856843) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 125357748158536) (lf 15369281699) (lf 15369281699)) (node (lf 15772246211) (lf 7305676349792728727578) (lf 15772246211) (lf 15772246211)) (lf 1144045712696983758)) (node (node (lf 112710479093893) (lf 1144039658134208523) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 7674737340853250474026) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711434936395595868)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 1103490771766001706) (lf 105016045559963) (lf 105016045559963)) (lf 122060287901856) (lf 3293463)) (node (node (lf 2214846491) (lf 1117009263874179124) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 7305631306099873546252) (lf 55531042021443) (lf 55531042021443)) (lf 57731273498665) (lf 3391821))) (node (node (node (lf 1204363) (lf 1138728) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 13690912844) (lf 3288670245) (lf 3288670245)) (node (lf 129756332400780) (lf 1044936279357980704) (lf 129756332400780) (lf 129756332400780)) (lf 111830139851395718072385586)) (node (node (lf 1433745) (lf 85767678656540) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 1103490770289606676) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 118759604551748) (lf 66526426882121) (lf 66526426882121)) (lf 140204310257855)) (node (node (lf 10805764245) (lf 918844280247222312) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 134705074077790) (lf 1564735) (lf 1564735)) (lf 15504007363) (lf 3227943)) (node (node (lf 14966579355) (lf 8412580091001303466042) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854519879) (lf 675621312529612820) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 136355080093896) (lf 3277151))) (node (node (node (lf 4630814725) (lf 954865381221548043) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 1144030862041071700) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 8560081973902582349860) (lf 13893198023) (lf 13893198023)) (lf 958517)) (node (node (lf 5435957261) (lf 7822284264148849655836) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 1103473178908606496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005339) (lf 972886377069330500) (lf 14967005339) (lf 14967005339)) (lf 3227907)) (node (node (lf 10404098780955983101962) (lf 126450683002920) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551866527) (lf 1103503967784779846) (lf 140200551866527) (lf 140200551866527)) (lf 1099008066820260004) (lf 3424565)) (node (node (lf 12953329821) (lf 128655343566906) (lf 12953329821) (lf 12953329821)) (node (lf 5436416071) (lf 7674737328758622568468) (lf 5436416071) (lf 5436416071)) (lf 131407411765419) (lf 3244399))) (node (node (node (lf 221195) (lf 13690830859) (lf 221195) (lf 221195)) (node (lf 1062946280492531852) (lf 1144040757645852758) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 941365585509941392) (lf 999900283486847014) (lf 941365585509941392) (lf 941365585509941392)) (lf 2039929)) (node (node (lf 1812111379) (lf 8486457122796149047324) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270054) (lf 1103512761596231716) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1827023) (lf 3244301)) (node (node (lf 10478164980977407000588) (lf 12482723892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595480224) (lf 6272559594774731063308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 135805324288167) (lf 3547567)) (node (node (lf 11476967587) (lf 9371999937318829768768) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 891795194289618966) (lf 128107668971721) (lf 128107668971721)) (lf 1941709) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 954848888546885643) (lf 548883) (lf 548883)) (node (lf 1324083581899038754) (lf 9150639012831959007304) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535388921869) (lf 7969885237237047148570) (lf 44535388921869) (lf 44535388921869)) (lf 1144045712428351662)) (node (node (lf 253969) (lf 15704342539) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1103473177566429196) (lf 12819226795) (lf 12819226795)) (node (lf 134154915848402) (lf 891809487940780080) (lf 134154915848402) (lf 134154915848402)) (lf 2007277)) (node (node (lf 14295408787) (lf 139646432870440) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 134702523875376) (lf 102816351084699) (lf 102816351084699)) (lf 1859683) (lf 3244315)) (node (node (lf 2080595991) (lf 704564) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 8560036924712169029644) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738601) (lf 3244369))) (node (node (node (lf 1597587) (lf 102258474123275) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9150611993433217990732) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 972865486348386336) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 1695883) (lf 837755296490618908) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 1103469879702585366) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486510664) (lf 972886383511928902) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 1153061708849987774)) (node (node (lf 14563942551) (lf 13422362664) (lf 14563942551) (lf 14563942551)) (node (lf 11732696719620923834398) (lf 134702925643838) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1876069) (lf 3162411)) (node (node (lf 1318945) (lf 8633995063081749282874) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 720657308803399700) (lf 127007486189767) (lf 127007486189767)) (lf 61030076801067) (lf 3375461))) (node (node (node (lf 90169886736517) (lf 12482723851) (lf 90169886736517) (lf 90169886736517)) (node (lf 11879669901) (lf 9371972926716181774420) (lf 11879669901) (lf 11879669901)) (node (lf 16040714439) (lf 7674737337554715590692) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 3288604689) (lf 900805693153017884) (lf 3288604689) (lf 3288604689)) (node (lf 12416606359) (lf 134700912377888) (lf 12416606359) (lf 12416606359)) (node (lf 14899888282) (lf 1071975465952673860) (lf 14899888282) (lf 14899888282)) (lf 3326211)) (node (node (lf 102814874558611) (lf 139646433148968) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1103509466014089296) (lf 1581121) (lf 1581121)) (lf 61029942616103) (lf 3359035)) (node (node (lf 12953329821) (lf 7822338327135587500096) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 7674755343157132083220) (lf 57729796874309) (lf 57729796874309)) (lf 1071986469458493610) (lf 3342703))) (node (node (node (lf 1269899) (lf 14227767307) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 936839987327434790) (lf 14295916739) (lf 14295916739)) (lf 1693419988130267224)) (node (node (lf 12013707411) (lf 9371900838335818137628) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 1103486373450989606) (lf 1581241) (lf 1581241)) (lf 17114587295) (lf 3162383)) (node (node (lf 103914654638235) (lf 12885426228) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 666609715228344332) (lf 4765294659) (lf 4765294659)) (lf 127008828350631) (lf 3162439)) (node (node (lf 12013854883) (lf 9150503904843137646664) (lf 12013854883) (lf 12013854883)) (node (lf 127557845983430) (lf 1044917583901917206) (lf 127557845983430) (lf 127557845983430)) (lf 69826438324271) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 8412670172889455689804) (lf 11745419427) (lf 11745419427)) (node (lf 100344827939109294114897932) (lf 7305658338692754096160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974931)) (node (node (lf 385035) (lf 16644137080) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1103509461450686476) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1044931877553078320) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 954848892909928580) (lf 1053944574500093992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 1103496269726875696) (lf 846779546229620890) (lf 846779546229620890)) (lf 7181492323) (lf 3391773)) (node (node (lf 6375596055) (lf 1144039658134208564) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 8560081960708442816524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282196222757367775272) (lf 3424597))) (node (node (node (lf 106501) (lf 9328836660) (lf 106501) (lf 106501)) (node (lf 10994736881380318601226) (lf 9371999943915899535436) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 7449731147) (lf 7969885240535582031904) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 1433759) (lf 1026906483658752028) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 1103486372377247766) (lf 1532083) (lf 1532083)) (node (lf 1777877) (lf 972891881070067792) (lf 1777877) (lf 1777877)) (lf 2105599)) (node (node (lf 14564139157) (lf 13690830888) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405471) (lf 134703730999364) (lf 106115691405471) (lf 106115691405471)) (lf 59930162274341) (lf 3309867)) (node (node (lf 1297054836638056464) (lf 8634031091878768312378) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1035937878814244998) (lf 7305703368091958116372) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 109412288176133265261412394) (lf 3506533))) (node (node (node (lf 4899282961) (lf 12886007872) (lf 4899282961) (lf 4899282961)) (node (lf 11879620749) (lf 9371999948313946046548) (lf 11879620749) (lf 11879620749)) (node (lf 12396576851988690042896) (lf 828759099599880230) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800679)) (node (node (lf 11879456909) (lf 8412634117704157593628) (lf 11879456909) (lf 11879456909)) (node (lf 12416508055) (lf 1103475378200330276) (lf 12416508055) (lf 12416508055)) (node (lf 6241820749) (lf 8560262136579375169606) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 12550627475) (lf 15704342568) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 1103512765085892696) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118798886) (lf 3162431)) (node (node (lf 1335331) (lf 8634031095177303195712) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 720658408315027478) (lf 7047028805) (lf 7047028805)) (lf 7315742821) (lf 3252619))) (node (node (node (lf 9887580933094851559428) (lf 125353654517846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7674737338654227218470) (lf 1744981) (lf 1744981)) (lf 9445854497302812229816)) (node (node (lf 14161207443) (lf 1144000075715493916) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1103496269055787046) (lf 1531963) (lf 1531963)) (lf 14967054497) (lf 3293455)) (node (node (lf 88521223348365) (lf 1144024264971190324) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 7969660049559096819724) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 116561655005256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 8781541974282720559126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361574202983892762670) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 13422477384) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206375243971) (lf 7305649328194964455450) (lf 129206375243971) (lf 129206375243971)) (lf 140203773485231)) (node (node (lf 112710479126669) (lf 15301927012) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 139653412798566) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 8781695105466144456742) (lf 51133264076821) (lf 51133264076821)) (lf 1007725)) (node (node (lf 29139004465171) (lf 128653330300956) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 1103478677137915946) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 14564335777) (lf 3162391)) (node (node (lf 846763051944411276) (lf 116554004594740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734143692867) (lf 693631312992616460) (lf 46734143692867) (lf 46734143692867)) (lf 1908841) (lf 3244363))) (node (node (node (lf 1204359) (lf 128652189450280) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 9371900864724097204300) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260748) (lf 101165807730720) (lf 114362968260748) (lf 114362968260748)) (lf 811091)) (node (node (lf 1187979) (lf 864776894657396764) (lf 1187979) (lf 1187979)) (node (lf 1369121227842846736) (lf 1103478675661520916) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777753) (lf 8191327243009885143088) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 1252047977422446610) (lf 105558888153128) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1581245) (lf 16443179076) (lf 1581245) (lf 1581245)) (lf 15369789635) (lf 3309861)) (node (node (lf 14966595743) (lf 17046683700) (lf 14966595743) (lf 14966595743)) (node (lf 12027664488512367419458) (lf 7674737324360576057356) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 136355080093924) (lf 3277145))) (node (node (node (lf 2483134469) (lf 139646432870411) (lf 2483134469) (lf 2483134469)) (node (lf 15771984035) (lf 1053958868151484500) (lf 15771984035) (lf 15771984035)) (node (lf 14027448519) (lf 8560036937906308562980) (lf 14027448519) (lf 14027448519)) (lf 991349)) (node (node (lf 139277) (lf 8412553052910864777244) (lf 139277) (lf 139277)) (node (lf 29140480991253) (lf 1103509462121775126) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040025) (lf 999903577189679166) (lf 2040025) (lf 2040025)) (lf 3162371)) (node (node (lf 118759605141654) (lf 14227767336) (lf 118759605141654) (lf 118759605141654)) (node (lf 12819325087) (lf 134706147213380) (lf 12819325087) (lf 12819325087)) (lf 1099008067021611234) (lf 3326257)) (node (node (lf 10805829789) (lf 125356808634426) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964805) (lf 936830091722784788) (lf 48933166964805) (lf 48933166964805)) (lf 131407546245291) (lf 3391851))) (node (node (node (lf 145140367032336) (lf 1117002667811340360) (lf 145140367032336) (lf 145140367032336)) (node (lf 15906152589) (lf 15301640278) (lf 15906152589) (lf 15906152589)) (node (lf 114912724066449) (lf 909828290939273254) (lf 114912724066449) (lf 114912724066449)) (lf 17114783975)) (node (node (lf 936845490254913676) (lf 9371864809538799108124) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819161239) (lf 1103500666968145956) (lf 12819161239) (lf 12819161239)) (lf 1576312102153994270) (lf 3326217)) (node (node (lf 15944730714125) (lf 918836583665713204) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 5903624713299868942348) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407277777095) (lf 3408193)) (node (node (lf 3422871587) (lf 8486529200181396406336) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 7305658333195195957270) (lf 119311039013063) (lf 119311039013063)) (lf 1941739) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 837755296490422283) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 9150611991234194735176) (lf 15369281669) (lf 15369281669)) (node (lf 8634004080183119200394) (lf 891797393312874522) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1144045712696983726)) (node (node (lf 13758472325) (lf 15436144742) (lf 13758472325) (lf 13758472325)) (node (lf 12819243183) (lf 9372063010803357253738) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 101166881472560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105589)) (node (node (lf 46732801122309) (lf 9372062967922403770396) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276715) (lf 1103500667370799146) (lf 105015911276715) (lf 105015911276715)) (lf 140752388292768) (lf 3326231)) (node (node (lf 2214846487) (lf 1144030862041055284) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 828753600296828940) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755017) (lf 3490125))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 1117004865827684428) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 7305766425083811184672) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 1695889) (lf 1053928081825529884) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 1103503964429336596) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426865737) (lf 122058139484228) (lf 66526426865737) (lf 66526426865737)) (lf 140203773386943)) (node (node (lf 12416376981) (lf 954873077803057192) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956091) (lf 134705745166440) (lf 69823350956091) (lf 69823350956091)) (lf 15504007331) (lf 3260711)) (node (node (lf 12819095703) (lf 9371810782835944980538) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511682) (lf 7305586274501646270484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136355080077512) (lf 3318163))) (node (node (node (lf 10000375941) (lf 102260353220619) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8634103163766457532500) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 101166076166180) (lf 14966972619) (lf 14966972619)) (lf 2040053)) (node (node (lf 270353) (lf 8412580074508629049372) (lf 270353) (lf 270353)) (node (lf 1387172460461588500) (lf 1103475377931894816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966939803) (lf 999907975236206660) (lf 14966939803) (lf 14966939803)) (lf 3252619)) (node (node (lf 10404224882845061103626) (lf 128649974693928) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114325167) (lf 1103509465343000646) (lf 17114325167) (lf 17114325167)) (lf 1099008067021611172) (lf 3473717)) (node (node (lf 1319069) (lf 136351925076026) (lf 1319069) (lf 1319069)) (node (lf 5973286983) (lf 7969885233938512265236) (lf 5973286983) (lf 5973286983)) (lf 129207851638955) (lf 3260783))) (node (node (node (lf 352267) (lf 13691347020) (lf 352267) (lf 352267)) (node (lf 1062952877965000844) (lf 15704342614) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728595) (lf 1044936279760633894) (lf 1728595) (lf 1728595)) (lf 13872496543863466164312)) (node (node (lf 1812127763) (lf 8634031075386093895708) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270038) (lf 1103475378334548006) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 2089183) (lf 3260685)) (node (node (lf 10478164982626875768844) (lf 1144016568389681204) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602264933327044768) (lf 6493920523659648335884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 128108608413863) (lf 3178821)) (node (node (lf 12013838499) (lf 136352327729216) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766045382) (lf 936831191234412566) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1957999) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 85770967367708) (lf 548899) (lf 548899)) (node (lf 10847144907794660253730) (lf 136352864600136) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 42336231399437) (lf 7305649331493499338784) (lf 42336231399437) (lf 42336231399437)) (lf 9372022478413690945710)) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1103478675124649996) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109332) (lf 936845484885573680) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2007229)) (node (node (lf 10537312389) (lf 864793387331960872) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221098) (lf 1103486374122078256) (lf 855787295844221098) (lf 855787295844221098)) (lf 6913040483) (lf 3277083)) (node (node (lf 4228112411) (lf 136347495612468) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 8560054939110678544396) (lf 55531042021381) (lf 55531042021381)) (lf 57731139051561) (lf 3260753))) (node (node (node (lf 1597603) (lf 112155286732811) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 9371972922318135263308) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 999887084515262496) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 1302663) (lf 864776894657495068) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 1103473178237517846) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486494280) (lf 999907981276201030) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 1153061708313116862)) (node (node (lf 14564139159) (lf 954875276826345512) (lf 14564139159) (lf 14564139159)) (node (lf 11732696719070832476190) (lf 1103490773108179006) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 57731139264549) (lf 3195179)) (node (node (lf 35736342749213) (lf 112162668904506) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007486173379) (lf 7305631310497920057364) (lf 127007486173379) (lf 127007486173379)) (lf 61030076604459) (lf 3391845))) (node (node (node (lf 1237127) (lf 1144016568389681163) (lf 1237127) (lf 1237127)) (node (lf 11476967565) (lf 126458065109076) (lf 11476967565) (lf 11476967565)) (node (lf 16040845519) (lf 7969885242734605287460) (lf 16040845519) (lf 16040845519)) (lf 8523817079)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 1103490771094913056) (lf 12819308711) (lf 12819308711)) (node (lf 14899822746) (lf 1044957166320730180) (lf 14899822746) (lf 14899822746)) (lf 3350935)) (node (node (lf 10537361555) (lf 15301640232) (lf 10537361555) (lf 10537361555)) (node (lf 35738356162593) (lf 1103512764549021776) (lf 35738356162593) (lf 35738356162593)) (lf 57731273252903) (lf 3391803)) (node (node (lf 1319057) (lf 8412634137495366893632) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 7969930269934786052116) (lf 5436416069) (lf 5436416069)) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 17046683734) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 972868784883269670) (lf 14295916691) (lf 14295916691)) (lf 136904835801273)) (node (node (lf 14161191059) (lf 1026906483659030556) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 134701315031078) (lf 16711688377) (lf 16711688377)) (lf 17114587295) (lf 3211535)) (node (node (lf 86322065875085) (lf 954873077803057204) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 7305577262904345001996) (lf 5033730115) (lf 5033730115)) (lf 135805726941383) (lf 3211591)) (node (node (lf 15235080355) (lf 9371864833728054919240) (lf 15235080355) (lf 15235080355)) (node (lf 127557846040777) (lf 7674737329858134196246) (lf 127557846040777) (lf 127557846040777)) (lf 69826438291535) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 8486457149184428113996) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323595) (lf 7674593220167616217120) (lf 130306155323595) (lf 130306155323595)) (lf 974899)) (node (node (lf 385055) (lf 17046757502) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1103512759985618956) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7674737344151785357360) (lf 52232775720983) (lf 52232775720983)) (lf 69826438225983)) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1103500667773452336) (lf 855786745484361882) (lf 855786745484361882)) (lf 6913024067) (lf 3178785)) (node (node (lf 6375858207) (lf 15435874356) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 891813890684928012) (lf 1630279) (lf 1630279)) (lf 136904835916005) (lf 3490133))) (node (node (node (lf 172037) (lf 125351036878859) (lf 172037) (lf 172037)) (node (lf 90068884532267569981440010) (lf 136353133035596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8560181050895361425440) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 1695903) (lf 10469408796) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 134700241289238) (lf 1466531) (lf 1466531)) (node (lf 14564368585) (lf 999917876880851032) (lf 14564368585) (lf 14564368585)) (lf 17249067201)) (node (node (lf 14564139169) (lf 1144026463994478632) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117051) (lf 134704133701700) (lf 140200686117051) (lf 140200686117051)) (lf 107598678076773038304280644) (lf 3178801)) (node (node (lf 1297071879269629980) (lf 116560715481146) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1035941177416278150) (lf 891813891221798932) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 109412288167125515646877738) (lf 3539301))) (node (node (node (lf 145138219352068) (lf 12885426187) (lf 145138219352068) (lf 145138219352068)) (node (lf 15906250917) (lf 136353669906516) (lf 15906250917) (lf 15906250917)) (node (lf 1513254010252492816) (lf 8560081975002093977638) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8523800663)) (node (node (lf 14026940557) (lf 8486421093999130017820) (lf 14026940557) (lf 14026940557)) (node (lf 16577405095) (lf 1103478676735262756) (lf 16577405095) (lf 16577405095)) (node (lf 6241820701) (lf 8781623065464292442182) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 16643981352) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691323553) (lf 1103509466953613406) (lf 106115691323553) (lf 106115691323553)) (lf 131407277777123) (lf 3244351)) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 7305631311597431685142) (lf 5973352521) (lf 5973352521)) (lf 7315742797) (lf 3375481))) (node (node (node (lf 81000833945388945089052676) (lf 1106006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 7969885243834116915238) (lf 48933972369429) (lf 48933972369429)) (lf 9445854496202495295672)) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1103500667102363686) (lf 34638576050203) (lf 34638576050203)) (lf 17248805073) (lf 3326223)) (node (node (lf 103914654638221) (lf 954875276826345524) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 8191020978444014092300) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 3342663)) (node (node (lf 1351717) (lf 9150539933640156676168) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710474) (lf 7969930271034297679894) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 140203773485287) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 85770966892555) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1144024264971305032) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772262603) (lf 828753601236353050) (lf 15772262603) (lf 15772262603)) (lf 140203773452495)) (node (node (lf 13758505101) (lf 15301640203) (lf 13758505101) (lf 13758505101)) (node (lf 7449600047) (lf 9372063008604333998182) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 7305703380186586021930) (lf 48933972254741) (lf 48933972254741)) (lf 1007709)) (node (node (lf 46732801122323) (lf 9371999917527620468764) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 134702523826218) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 17248690337) (lf 3227927)) (node (node (lf 846764701413179532) (lf 1026937269984591924) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55530236715075) (lf 7305604284502109274124) (lf 55530236715075) (lf 55530236715075)) (lf 66527500755045) (lf 3260747))) (node (node (node (lf 1335431) (lf 1105960) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1026932871938097228) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963875027697804) (lf 891813892027105312) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 811059)) (node (node (lf 1187975) (lf 918820090991149084) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681310224) (lf 1103486372243030036) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603593) (lf 108863999754308) (lf 48934106603593) (lf 48934106603593)) (lf 140204310388959)) (node (node (lf 1237139) (lf 12885426216) (lf 1237139) (lf 1237139)) (node (lf 12953559197) (lf 134703463465030) (lf 12953559197) (lf 12953559197)) (lf 15369789603) (lf 3162407)) (node (node (lf 10671579287) (lf 1144050653250650164) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347394) (lf 7969885229540465754124) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 128108541542600) (lf 3342681))) (node (node (node (lf 4630618117) (lf 900822189115768890) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 14227783764) (lf 15772115115) (lf 15772115115)) (node (lf 14966989007) (lf 8781397866791225835556) (lf 14966989007) (lf 14966989007)) (lf 958565)) (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703204) (lf 1103509462390210586) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885001) (lf 7969885257028256448574) (lf 16711885001) (lf 16711885001)) (lf 3187075)) (node (node (lf 118759605141652) (lf 1144030862041055272) (lf 118759605141652) (lf 118759605141652)) (node (lf 17114325179) (lf 1103496271203270726) (lf 17114325179) (lf 17114325179)) (lf 9003074085041039229092) (lf 3375413)) (node (node (lf 12953329823) (lf 9371972912422530613306) (lf 12953329823) (lf 12953329823)) (node (lf 4899528773) (lf 972858889278619668) (lf 4899528773) (lf 4899528773)) (lf 131407411962059) (lf 3441003))) (node (node (node (lf 1138699) (lf 1144024265575612488) (lf 1138699) (lf 1138699)) (node (lf 846773498378748044) (lf 1144039658134208598) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027432081) (lf 936849888703545382) (lf 14027432081) (lf 14027432081)) (lf 2089207)) (node (node (lf 1204243) (lf 954848888681562140) (lf 1204243) (lf 1204243)) (node (lf 16577454247) (lf 1103503965503078436) (lf 16577454247) (lf 16577454247)) (lf 1576329145188204574) (lf 3178765)) (node (node (lf 18143888187405) (lf 954865381221548084) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545776) (lf 6051198665889813790732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407277777063) (lf 3440961)) (node (node (lf 6644097059) (lf 125357211287616) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 792716002353086486) (lf 128107132035271) (lf 128107132035271)) (lf 15906676941) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 918820090991050763) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 126457259802696) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 7453376403172240179226) (lf 1679437) (lf 1679437)) (lf 1076488969238724782)) (node (node (lf 13758603405) (lf 15435874315) (lf 13758603405) (lf 13758603405)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 1044936280431722544) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2105581)) (node (node (lf 10182981046450943836164) (lf 116553870114856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 1103503965905731626) (lf 105015911276699) (lf 105015911276699)) (lf 140752388227232) (lf 3162395)) (node (node (lf 4228128799) (lf 125351037157428) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 747674508521160716) (lf 55530505183301) (lf 55530505183301)) (lf 66527500754985) (lf 3178833))) (node (node (node (lf 1597579) (lf 139647037456424) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1144026463994560588) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 891800691847757856) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 1302667) (lf 10469310492) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1103509461987557396) (lf 1466419) (lf 1466419)) (node (lf 1549287205854937160) (lf 127555697705028) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1153061708850118878)) (node (node (lf 14563860629) (lf 109956934729768) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956063) (lf 127555697860712) (lf 69823350956063) (lf 69823350956063)) (lf 15772442819) (lf 3309863)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (node (lf 113812943986883) (lf 693635711039127572) (lf 113812943986883) (lf 113812943986883)) (lf 1925227) (lf 3514795))) (node (node (node (lf 11074117765) (lf 1026922976333217803) (lf 11074117765) (lf 11074117765)) (node (lf 11879669925) (lf 125358553464916) (lf 11879669925) (lf 11879669925)) (node (lf 16040714443) (lf 1044936279626416164) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 401425) (lf 105563585773596) (lf 401425) (lf 401425)) (node (lf 12819308723) (lf 1103478676466827296) (lf 12819308723) (lf 12819308723)) (node (lf 14161633435) (lf 972891874627551300) (lf 14161633435) (lf 14161633435)) (lf 3285391)) (node (node (lf 87421711769747) (lf 704552) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 1103512763877933126) (lf 17114325151) (lf 17114325151)) (lf 1892455) (lf 3506485)) (node (node (lf 106113677893777) (lf 139650460008506) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028807) (lf 8191246162823429537812) (lf 7047028807) (lf 7047028807)) (lf 1071986469458690250) (lf 3285391))) (node (node (node (lf 614411) (lf 1144026463994478603) (lf 614411) (lf 614411)) (node (lf 1062952877562298508) (lf 1117021358502264918) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5839167571) (lf 1071957877524906022) (lf 5839167571) (lf 5839167571)) (lf 1693419988264583272)) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 1103478676869480486) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1826975) (lf 3293453)) (node (node (lf 88521223397525) (lf 918839882200645684) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 828743704692031500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407143526599) (lf 3195205)) (node (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (node (lf 118761216090310) (lf 972859988790247446) (lf 118761216090310) (lf 118761216090310)) (lf 69826438324327) (lf 3375485)))) (node (node (node (node (lf 9518817198302440800260) (lf 1026906483658555403) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1324114368627277863) (lf 139651399532616) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 44535388872717) (lf 828753601639006240) (lf 44535388872717) (lf 44535388872717)) (lf 1007735)) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1103490769752735756) (lf 12819226791) (lf 12819226791)) (node (lf 134154714497172) (lf 972874282441408560) (lf 134154714497172) (lf 134154714497172)) (lf 1941693)) (node (node (lf 14295474325) (lf 918836583665713192) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844221082) (lf 134701986119728) (lf 855787295844221082) (lf 855787295844221082)) (lf 7181475939) (lf 3293467)) (node (node (lf 6375596059) (lf 139646433148980) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 792710504794947596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500509225) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 116553870114827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 126457528238156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 1044923081460056096) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 1433735) (lf 918820090991247388) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 1103475377260806166) (lf 3959840803) (lf 3959840803)) (node (lf 14564368585) (lf 1044943977549987910) (lf 14564368585) (lf 14564368585)) (lf 1148553160883421374)) (node (node (lf 12416458901) (lf 112155958018088) (lf 12416458901) (lf 12416458901)) (node (lf 12953575611) (lf 1103509464806129726) (lf 12953575611) (lf 12953575611)) (lf 59930430971973) (lf 3244331)) (node (node (lf 35736342732817) (lf 9371864826031473524794) (lf 35736342732817) (lf 35736342732817)) (node (lf 927851487757353094) (lf 828753600833699860) (lf 927851487757353094) (lf 927851487757353094)) (lf 109412288176133265261609034) (lf 3424613))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 12684976269) (lf 128657088397396) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 8781695104366632828964) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 5436219409) (lf 7822338307344378200092) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 1103509462792863776) (lf 12819308695) (lf 12819308695)) (node (lf 14094516378) (lf 7969930297422576746566) (lf 14094516378) (lf 14094516378)) (lf 3449251)) (node (node (lf 12550643867) (lf 1117018059967332392) (lf 12550643867) (lf 12550643867)) (node (lf 175926223028272) (lf 1103503968992739416) (lf 175926223028272) (lf 175926223028272)) (lf 61029808136231) (lf 3473723)) (node (node (lf 1581217) (lf 8633995066380284166208) (lf 1581217) (lf 1581217)) (node (lf 57730333745221) (lf 693636810550755350) (lf 57730333745221) (lf 57730333745221)) (lf 1071985919098699946) (lf 3359091))) (node (node (node (lf 1663115) (lf 1144030862041055243) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 999890383050145830) (lf 1728707) (lf 1728707)) (lf 9445854497302812360920)) (node (node (lf 10403111059) (lf 10469687324) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 1103490771497566246) (lf 2039993) (lf 2039993)) (lf 14967054545) (lf 3244303)) (node (node (lf 103914386186389) (lf 109956934729780) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 135805726941351) (lf 3227975)) (node (node (lf 12013887651) (lf 8412670170690432434248) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7969885235038023893014) (lf 1663051) (lf 1663051)) (lf 13503516619794991923246) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 109960491499560) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 8634031101774372962380) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 7305676353091263610912) (lf 114912724082829) (lf 114912724082829)) (lf 1007715)) (node (node (lf 647199) (lf 17046683659) (lf 647199) (lf 647199)) (node (lf 35737416622121) (lf 1103464382010146836) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 7969885249331675054128) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529118)) (node (node (lf 152834129715218) (lf 900825483422728232) (lf 152834129715218) (lf 152834129715218)) (node (lf 12953559227) (lf 1103503966308384816) (lf 12953559227) (lf 12953559227)) (lf 106993846205060452603936802) (lf 3211553)) (node (node (lf 10805829787) (lf 15704342580) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 1044936278015803404) (lf 47834058006599) (lf 47834058006599)) (lf 128108608659657) (lf 3539285))) (node (node (node (lf 303109) (lf 1105972) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 7969930276531855818784) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 1695919) (lf 1144000075715215388) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 1103490770423824406) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 1044953873154637912) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 101165808402580) (lf 116554004594728) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953575583) (lf 134704670638148) (lf 12953575583) (lf 12953575583)) (lf 107598678076773038304280612) (lf 3211569)) (node (node (lf 10625612834976808796176) (lf 9371900854828492554298) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 1044936278552674324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 109412288176132714901618730) (lf 3457383))) (node (node (node (lf 145140366835716) (lf 13422878792) (lf 145140366835716) (lf 145140366835716)) (node (lf 12685025421) (lf 139652204838996) (lf 12685025421) (lf 12685025421)) (node (lf 14027448525) (lf 855785095410728998) (lf 14027448525) (lf 14027448525)) (lf 7986798679)) (node (node (lf 11879587985) (lf 8633995046589074866204) (lf 11879587985) (lf 11879587985)) (node (lf 16577405079) (lf 134701180813348) (lf 16577405079) (lf 16577405079)) (node (lf 6241755165) (lf 8560289158177139441734) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 1286173) (lf 17046683688) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 1103512766159634536) (lf 106115557171377) (lf 106115557171377)) (lf 128108608643271) (lf 3277119)) (node (node (lf 2885984291) (lf 9371900858127027437632) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 8560009908611962896406) (lf 7047094345) (lf 7047094345)) (lf 7315693645) (lf 3408249))) (node (node (node (lf 9887797105876965343236) (lf 704523) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 8191246172719034187814) (lf 51132995625029) (lf 51132995625029)) (lf 1040507)) (node (node (lf 14161240211) (lf 9371972895929856196636) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1103503965637296166) (lf 32439015923739) (lf 32439015923739)) (lf 14966988961) (lf 3178773)) (node (node (lf 103914386137229) (lf 112155958018100) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 8559955859918876213260) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 3457353)) (node (node (lf 29139809902627) (lf 9371900862525073948744) (lf 29139809902627) (lf 29139809902627)) (node (lf 12175328513094792527882) (lf 8781623039076013375510) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407411994831) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 9060024331) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 8486529204579442917448) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 7305658335394219212826) (lf 15772278987) (lf 15772278987)) (lf 140203773452463)) (node (node (lf 10537246853) (lf 15301959780) (lf 10537246853) (lf 10537246853)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 1044936280029069354) (lf 51132995510293) (lf 51132995510293)) (lf 893021)) (node (node (lf 29139004465157) (lf 136349911810076) (lf 29139004465157) (lf 29139004465157)) (node (lf 105016045559979) (lf 1103486373719425066) (lf 105016045559979) (lf 105016045559979)) (lf 140752388292816) (lf 3277079)) (node (node (lf 1302559) (lf 14227767348) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 720652910756888588) (lf 46734412128323) (lf 46734412128323)) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 1597575) (lf 327691) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1053954470104973388) (lf 7046766631) (lf 7046766631)) (node (lf 129756131049612) (lf 972878685319921696) (lf 129756131049612) (lf 129756131049612)) (lf 679987)) (node (node (lf 1302673) (lf 954848888546983964) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 134700107071508) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 114361557975108) (lf 66526426882133) (lf 66526426882133)) (lf 140204310388927)) (node (node (lf 1302679) (lf 1116998268757737512) (lf 1302679) (lf 1302679)) (node (lf 1548445) (lf 134703731900490) (lf 1548445) (lf 1548445)) (lf 15772475619) (lf 3211559)) (node (node (lf 12819095707) (lf 7527136375461634375738) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504451858498) (lf 8560181039900245147660) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1117020816129425608) (lf 3342685))) (node (node (node (lf 4630683653) (lf 918836583665713163) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 1117009263874195540) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 792723698934480932) (lf 16040730831) (lf 16040730831)) (lf 958549)) (node (node (lf 3288473613) (lf 7527136358968959959068) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 1103472079396962336) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005387) (lf 936857579513495620) (lf 14967005387) (lf 14967005387)) (lf 3195139)) (node (node (lf 1269787) (lf 125351037157416) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 1103500669249847366) (lf 140200551866543) (lf 140200551866543)) (lf 1099005867797004452) (lf 3391797)) (node (node (lf 1319071) (lf 126456320278586) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 999880487445495828) (lf 57729796874311) (lf 57729796874311)) (lf 131407411962027) (lf 3457387))) (node (node (node (lf 106507) (lf 954875276826345483) (lf 106507) (lf 106507)) (node (lf 1062952877965000868) (lf 15435874390) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14027399313) (lf 972878685722574886) (lf 14027399313) (lf 14027399313)) (lf 2023655)) (node (node (lf 1543675923) (lf 8412670146501176623132) (lf 1543675923) (lf 1543675923)) (node (lf 16577454231) (lf 1103509463061299236) (lf 16577454231) (lf 16577454231)) (lf 12913288357382309134366) (lf 3195149)) (node (node (lf 51129505521685) (lf 1026922976333217844) (lf 51129505521685) (lf 51129505521685)) (node (lf 9445602264933595545760) (lf 6124985642184786214924) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 135805324288199) (lf 3522881)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906183) (lf 101165136642070) (lf 128107668906183) (lf 128107668906183)) (lf 1941733) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 954848891969896476) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 128656283091016) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921925) (lf 7674737332057157451802) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712696787118)) (node (node (lf 7526974222789667537028) (lf 15704580202) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1103463281961631756) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 7305766433879904206896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2105533)) (node (node (lf 10537312403) (lf 426024) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 1103509463463952426) (lf 105015911211163) (lf 105015911211163)) (lf 140751985574048) (lf 3195163)) (node (node (lf 6375612447) (lf 126450683002932) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 7305658327697637818380) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 3211601))) (node (node (node (lf 1335443) (lf 139646432772107) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 125358016593996) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 936836688792551456) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 1433739) (lf 1144000075715117084) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1103512760522489876) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495457864) (lf 936857586492899398) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1153061708850118846)) (node (node (lf 12416458903) (lf 1026930672914726952) (lf 12416458903) (lf 12416458903)) (node (lf 11732417495893935505438) (lf 134706147819630) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15772442787) (lf 3326247)) (node (node (lf 14966841503) (lf 7822338323837052616762) (lf 14966841503) (lf 14966841503)) (node (lf 127007083520195) (lf 7305604288900155785236) (lf 127007083520195) (lf 127007083520195)) (lf 61030211084331) (lf 3342691))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (node (lf 12685025451) (lf 9150611997831264501844) (lf 12685025451) (lf 12685025451)) (node (lf 14966972615) (lf 1044925280483311652) (lf 14966972615) (lf 14966972615)) (lf 2007253)) (node (node (lf 663569) (lf 9371810766343270563868) (lf 663569) (lf 663569)) (node (lf 12416606375) (lf 134702523744288) (lf 12416606375) (lf 12416606375)) (node (lf 14899888330) (lf 999917870841004100) (lf 14899888330) (lf 14899888330)) (lf 3318163)) (node (node (lf 10671595675) (lf 136347495612456) (lf 10671595675) (lf 10671595675)) (node (lf 9371810785588751483038) (lf 1103509465611436106) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 61029942616135) (lf 3522869)) (node (node (lf 10805813393) (lf 109964048269376) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 8560181044298291658772) (lf 48933703852101) (lf 48933703852101)) (lf 1071986469458690218) (lf 3309935))) (node (node (node (lf 1155211) (lf 1026937269984591883) (lf 1155211) (lf 1155211)) (node (lf 1062952877964951692) (lf 1144042956669141078) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1745107) (lf 891803990382641190) (lf 1745107) (lf 1745107)) (lf 1693419988264583256)) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 134702523793446) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 17114587343) (lf 3326221)) (node (node (lf 88521223397517) (lf 105558888153140) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 7010429357724455305228) (lf 1597507) (lf 1597507)) (lf 131407143526567) (lf 3227973)) (node (node (lf 11476983971) (lf 112163608428616) (lf 11476983971) (lf 11476983971)) (node (lf 127557309112518) (lf 999881586957123606) (lf 127557309112518) (lf 127557309112518)) (lf 69826438324303) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269666) (lf 954875276960628812) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 100344827939107644646129676) (lf 747685503637438496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974947)) (node (node (lf 253963) (lf 16643981323) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 891789700288266252) (lf 16040452263) (lf 16040452263)) (node (lf 134154915848340) (lf 999895880608284720) (lf 134154915848340) (lf 134154915848340)) (lf 140753864851644)) (node (node (lf 14295408773) (lf 954865381221548072) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844155546) (lf 1103490772168654896) (lf 855787295844155546) (lf 855787295844155546)) (lf 6778806339) (lf 3326235)) (node (node (lf 4228112407) (lf 15301640244) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 7305703363693911605260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282128667113555558440) (lf 3391829))) (node (node (node (lf 1089541) (lf 5771788299) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 128656551526476) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 7674737335355692335136) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1695879) (lf 954848888547082268) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 1103478675795738646) (lf 3959840787) (lf 3959840787)) (node (lf 16711885013) (lf 1071965575314260038) (lf 16711885013) (lf 16711885013)) (lf 17249067257)) (node (node (lf 14563942549) (lf 1026932871938015272) (lf 14563942549) (lf 14563942549)) (node (lf 106115691405487) (lf 134703462531140) (lf 106115691405487) (lf 106115691405487)) (lf 57731139018789) (lf 3260715)) (node (node (lf 10625612834976808796176) (lf 8412670162993851039802) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 7305658332095684329492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 109412288176133265261609002) (lf 3457381))) (node (node (node (lf 1630343) (lf 900825483422728203) (lf 1630343) (lf 1630343)) (node (lf 12685025445) (lf 9150639019429028773972) (lf 12685025445) (lf 12685025445)) (node (lf 12396576851988690042896) (lf 828755801064947750) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147479)) (node (node (lf 10805715085) (lf 918820091662532636) (lf 10805715085) (lf 10805715085)) (node (lf 16577454265) (lf 1103473179177041956) (lf 16577454265) (lf 16577454265)) (node (lf 122059885199514) (lf 8191327255104513048646) (lf 122059885199514) (lf 122059885199514)) (lf 3514795)) (node (node (lf 12550660251) (lf 15435874344) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028256) (lf 1103509466550960216) (lf 175926223028256) (lf 175926223028256)) (lf 108203214782563847118798918) (lf 3522875)) (node (node (lf 12953329809) (lf 112163071557696) (lf 12953329809) (lf 12953329809)) (node (lf 5973286981) (lf 7305604289999667413014) (lf 5973286981) (lf 5973286981)) (lf 1941613) (lf 3391859))) (node (node (node (lf 1155085) (lf 125351037157387) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 9371981942711529554020) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1044926379994939430) (lf 1728659) (lf 1728659)) (lf 9445854497302812360888)) (node (node (lf 12013723795) (lf 1116978477548617756) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1103492970520854566) (lf 16711688377) (lf 16711688377)) (lf 17248805081) (lf 3260687)) (node (node (lf 103914386186381) (lf 13422362676) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3260743)) (node (node (lf 15235113123) (lf 8634031099575349706824) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 8191246163922941165590) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13503584176538181550126) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 792721499911225376) (lf 130306155323533) (lf 130306155323533)) (lf 1007699)) (node (node (lf 647215) (lf 17046790270) (lf 647215) (lf 647215)) (node (lf 35737416572945) (lf 1103469879568367636) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 8191246178216592326704) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902529086)) (node (node (lf 1252047977422446610) (lf 918839882200645672) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1548475) (lf 1103509463866605616) (lf 1548475) (lf 1548475)) (lf 15504023779) (lf 3244321)) (node (node (lf 10805829783) (lf 1144042956669141044) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 891789696731480076) (lf 56630687899719) (lf 56630687899719)) (lf 136904835899593) (lf 3359063))) (node (node (node (lf 565253) (lf 425995) (lf 565253) (lf 565253)) (node (lf 15772016811) (lf 9372062994310682837068) (lf 15772016811) (lf 15772016811)) (node (lf 7449862223) (lf 6494001601647080685604) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450)) (node (node (lf 7600842271574581133446) (lf 7527109337371195686940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 1103500666028621846) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 891817184522174526) (lf 16711885001) (lf 16711885001)) (lf 17249018049)) (node (node (lf 118757994446996) (lf 1026937269984591912) (lf 118757994446996) (lf 118757994446996)) (node (lf 17114341567) (lf 134705073340484) (lf 17114341567) (lf 17114341567)) (lf 107598678058756990325784612) (lf 3244337)) (node (node (lf 1297071879269629968) (lf 1026922976333447226) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1646665) (lf 7305766418486741418004) (lf 1646665) (lf 1646665)) (lf 131407546245347) (lf 3309929))) (node (node (node (lf 1188989886728896516) (lf 13422362635) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 15906250893) (lf 9372062998708729348180) (lf 15906250893) (lf 15906250893)) (node (lf 14027448521) (lf 101166210383910) (lf 14027448521) (lf 14027448521)) (lf 17114800375)) (node (node (lf 14027071633) (lf 112160655638556) (lf 14027071633) (lf 14027071633)) (node (lf 12819259559) (lf 1103490771363348516) (lf 12819259559) (lf 12819259559)) (node (lf 1567303803253391388) (lf 8781695123058330501190) (lf 1567303803253391388) (lf 1567303803253391388)) (lf 3260681)) (node (node (lf 18143888236565) (lf 1144050653250650152) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 5534689831825006821388) (lf 106115288670369) (lf 106115288670369)) (lf 128108608643239) (lf 3309887)) (node (node (lf 3422855203) (lf 1026926274868330560) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 828753600967917590) (lf 7047159881) (lf 7047159881)) (lf 15906726117) (lf 3424633))) (node (node (node (lf 9731940485) (lf 1138774) (lf 9731940485) (lf 9731940485)) (node (lf 7449468971) (lf 128658296356966) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 7969930279830390702118) (lf 51132995624981) (lf 51132995624981)) (lf 1007723)) (node (node (lf 7748434236364146507923) (lf 8634112140179386712092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 1103509463195516966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17248805025) (lf 3195157)) (node (node (lf 846764701413228692) (lf 13690830900) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235375299) (lf 8781316788803793485836) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 3162443)) (node (node (lf 55528894275619) (lf 1026930672914841672) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 720660607338283034) (lf 13893214411) (lf 13893214411)) (lf 131407411994799) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p28134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19246c3467b8c9619ea2a2c64d0a89102e03a840a843f015410f424b80e6092a33ac64b0ce90ede02b83b6811f01bc04745438c9a150a2a5c64d0a95151e32685468a9319342a444978c9e125a249c64f0925125632784948cef192c33b46798c9619e20adc07102b50ee602b83b88777015c1dd4d0d86ee34326adc6b90d2d34f614c8d808e4b088c06882751ab61b643f487251a7936c66d8805a9b7b14b401a46dd8dba1f6439f8dbc9c5b03346ad4e2b883e3402714c5e904cd36ae13b80d11b79358e2f484208ebf064c6d543bd80ae0ef2396cd630e2b1eac3af436b8e2a1cb21b1c36b0d1e0d8a3c3c7610f0d1c363f4870c9c4f019c063804300f13896073811c9c4709b4710c0d90555387e17882aa9c3b01c40d48e0e9c37080c67b4e19833e02fa70bc1e704191cce09280fe84771ccc11d475d85e20d9a37bc2930c25028605086f70f9a1d741984e158dee0282709c4c10a1d38460708443017d383e0708e0d888a02fa369c6d300f9382e14682aa9c1307241b64e0784463522699c06b02451bc60508d330de1373e0728dce9c0b1dc436c4e0380da1b3c6f04e0181d606446e74dff80aa0f942b583ba9bfb103423446f981421be43d587cf0d3617da6cfcd9f037d0ff61ba83fc9bf709ec69e4df981c237d26fbc7730f031fac3c04df580e60a1c05f477581421bc43f486d900be00146e546f581421bc437a87e90fb21b643ba8df380ba37c600383a29bdf015414480be9bdb0f4c22b4d83832601a46c14deb807201f26f4c2ef025e0ba26f3c0a10df21eac3e785f69bcb02ac1554de39aee1cd26e9c0cd086a374a6f0c42d06ea377e1e483a49bb7376c0504ddd8526183a6edc6f51bb335dc02f4dd7800e017237dc6fb01410ff62d983fc9bab35dc3c84dd3845e0f346b94dd181421bdc3e6875d065d373e24f81229b9b1bc4050433385f60cca6e5cd3f04251f5e3f887d70c51372619482ee9b8f088401e805a9b8b35dc39f4dc38e26018a6e0c0cb044609d46a44dbf807e0f6402e4dbd86a60a926a4cd630f561cb4108800f000a35226b1c6e10e12358a6ddc69b066136e63e6875c9b6f1c143884d51802a02846a886c68e731eac39c4d05886234123b7c7d90edd36d60f4826a8ef71d843bd4db386b20aaa38ac7ab0e291b4e36980a08de71bcc0504d058142116c68286f09b6335ec0db4daf818601e402e8dad9aee1ba26d5c0eb023908d617d82349b530a2c1a74d9d817236726d3c06b046936363218d8c9b4b03741af8d949b470cac1aa47538fe21d4a6d0c0cb031606dc08e8d9f8e0a1c7a6cec0a70555366e06e82aa9b331e543b086ee9b2f1ce43d586ec9b2b0a241554d938fbe1d926c8c66d1b1f1a243ee87f10fdd1b5e36b879a9b1b194c33647e187ca11a23efc7e10fbd362e37c80a08f2f1fc43cb4d898c920abc1634d87855e0b126c2c4470c1d1fee3fe87fb0d411bfe37f87eb0db5360e07581229b03111c05f45f38dee1cac05085f3042d35fe11b87338142354439947318fd21cc26bec1e10aaa085a394c7d90e5135ee38f8d778fb21b726adc2231aed048e0508d5b02451d463fe87509af319241628d370cd91cf6399873d054535de01d805a8dcf1fac373473b8e760a8a365c0a10dea1b2c39482149ae31fac39946d38de21fa437246cf8ef6028436986fa8d8b1c9439686c50d9e1b643bc8d709aeb1bd40504d7381421bc437a86c50d961b643ba8d719ab2017a6b7c3711adb02841d286f51ad71f643ba4d698e5a1eac3bc4d6783c2084a6b2c375093e0eaa6b1c05b0006047239ec7eb0e79358603a8d5f888202fa6aecd5b01411b3636680a08e0b1f643824d5b8e0a1f6437a46cd8d9a1bda3a0c6cf0e81356600383a48e071fa43814d57807a032c69dc05b0e27028469d86d88e0f1f3438946cd8d9a1c1c08e4d459a8a1c926aac1910239354e3f487248e1f1fac38747718fd21dc26a8c7eb0de5353e1ad834e9a9b1c6c0dc4d4b8e0e1f343954d49823a016c6a3c7031a8b1fa436c4d438fd61bfa6a0c6cf0e591f0e3f887c29a7f1cb405086cf0df134f60f082108e77028439d8d3b8fd21bc269cc055052a079c10f4d2b8ca61a7c673866a8fdb1fb43444ce98ca633a2248c64f092107ce695875083e307c40f9863e8daf1b5c3f246a18ca61a82694cd290ea134de3ee87478fe21d1a36ac7df0daa1d941aa4d3585360d52699c6c51a631e3422c4d2f8cc2192c35f82f30cf134b60f580348d4319f43504d2b8ffa1d123a4c2c703db1a240f687488cdf190c33747998fc21e62694c7fd0fb51e7e3fe879e9a4f1f843a44d258bc2348e20284209a43191c252846d0911347e51d8585146919ee35e867a9a3b0c7c18c47598fd21d6268dc6bb1a330c8c34b43b580ae0ed268bc7771a2b1f343834d13876e34462ae85670c7d343e05880b700691ed634487b503db1f843f941eb83d607b431f4d0d80ae11241da4d0b88a602fa684c0dd1a0f0d7c1554d058fd21e32681c28d0c213406282869699ff13ec34b4cfd864e1a5a67dc62f19f30c9434b4cf78c8619b429e8cf58fba1ece3f887b299e718bc678c5e90d2d33be07980fd02fd33b622f8467017d33ae32186530cfa15fc2c085830bd633a6336869f19cf1f6c672c7fd0ff511ce23884730069338e321866f0c360b12335c6430cd5) (q (ReplayFast.packedGroup 6 0x3cde1178c6a9e6b0a040cd8d749e67069c187815a9e63196434f4f2f81ba3cb60d080be9e570374794c1a3017d3c9e22883ba9e4b110c23442fd8d020bf43eb4ce3973a01045de476586ae1d8c3b287470fbe338a791c58f14193c862c5858514111fee3fd87da99eb33d43364f1f9e2a02fc03883189e3b10442078b708fdf00e43f74eab9d560e8a78dc78700293c6606f80d716ed3c5e2d9873c9c6b011c71a4f1580e60a4405f4f13890a12b2086c3d7090a043402e46ff81ce03ac5b0410d8dfe0432788c6c70db5378e6f18da69e1f07746d34f0d8d721ab2785c5291e13199c31f4f0784e6077411b4f05887a153c1d24ef388923bca6aec18b1aba0482781c5b7065208c41894f01866a0ae41894eff811a061277ec50b0a1a13042344efb9342243c2c889969ccb0db4732850e9df31afc34b4ef781de056a77ac46f09213bce1bb83b68fab1e6c3ea4ecd8bb23b32311c7970f6614ec3118488882f13641c884169de30cac1814eef848a34723f2c4a70fca122a776c1d106cd3bae20284ce9dd3055426847e58f361f943374ee78ca619ba772c291069d3b8e292852300693b8623784ce9dbf18d42674edd863e1a5a0e7cd9306ad070e0e781c3017d05a608481689db7129c7654ed986520d5a76bc2450b9d3b5634486150cdd3b4e6c7866a9da309141894ecf855e0c12766c06d00d63b22765cd8f0cdd1aa635483149d9314542dd4ec78ef235ac6a08ec59aea002c1094ec380da10e43bf4ec180de035c05f4ebf809e083275ec375079a3aee1d28e0500bd38360d180df1c193ae624f87f11a2e047a75bc16500f10cbe13b8353065d3ad6326820c9d6700fc066822f07b2017a758c5270b99374613b83531ba13abe0638413008a01f2369c0c7082601143694ead807e0f141d28eab9c0a0172754cc95193a0f5c6484c95878a0f2c64a4ea7851a3a96223860c9d47069407a815a9d4317a42134e9f8982142272cc0791cb206e274ec353031a36c274dc19702393a66077819d02da056a74bc0c9008a105403e4e4f8bbe393a74ac15b01fa133a749c3e91ac93a4601e805e9b7b14bc6de4573806203c407983bd0adb15b42b9863e9d1f1994356437b86f60de431f423b80d609f417d823a9d1b35141094e8b8ebe352c1084e8985160d64741417b82f63402743c443076d3a1624d811e9c63076c7188dc69d0703841554e8188621dfa73fc053035602fa73ec35d0d2d39ee01c83d3082a39e602e8e779b5a01ea73ac79508b539ce2f085d29a9b1c0c6a64e718a42150a737c34f1cd30c847344e1980a63862736c28b1b3539ae13f8d749aaf09746ab4e6985720c62733c35905160aaa19cc339017d399614581af1c1d342e0d78d0a9cc718443078e618a4e174a72fc371074539762f1826c9a7b06ac0298d3c9cb706e403d8e598dce1c7272bc4d90d11377e2298dde9cab113c1de4e5384ea15442fa4d0b8532342a728c44f0775393e29085d29c9b375422b4e4b9af606e271bc44f0769377e3558e368e0335dc38087051bbe0172724c03900b5391e15782fe9c8b105403d4e4388860ed2720cd531bf538fe2b183bc9c7b047c6a582169aaf035c6ab426384c6098434b4df18efe1bec36c877b1be2017a71dc49f023d38e63bf8d4c9c6f0a643084e35890a04326dbc11f1b6e0522719c54d077938c636c8d53042138ae1b883a49c4b110c1de4e118bc6099a701c29904d3114405f426584d21a541324ded8e7208da6f5c5e304d5365e03c8d97046d377e08684a5023d374e6f1805e9b9b016c6a38d549b8310cc22c4daf8db2360e381811c8e7b09cc0ee873d046d359633985a89aaf38ac2344d2b9ad20e92369c0670da517ce14185f29a27015c6894ce980da374a3fec4351c051fe60c58d56846b01ac11a47f7819e37b23fac43108b50ff603683fc8fe70a046c147f1886e35923f7c0671b5d1fae33e8ce88fd3062c71247d980ae38423e9c18b023d1f460c58dc08f9f10bc6ef47c780ce37aa3d7c67d1a5516f633f85bc8b7319fc2dc45bb8cfe16ea2dbc67f0b6d16d633f85b48a7f191429f407d80ce01f211bc06b046d05260348148829701a40a5407980ce01e21fcc06d07f10fde03683f687f701b41fd407b80ce01ea164c64905910b1e32482c685971924165448d8c8e1232247c647091d122e323848a858b1924162466d8c8619b234ec67d0d390bfe34082fe860b1a0418243038d020c0a180c681060119c632186708913191c244469f8cfa1a7a11cc06b0471150632285408a77191429d453d8c8a14f23d6c7f10f5d1e263f887888e331fc438c46c98fb21b22380c7d90e011dfe3f48dcc8d871fa436147698fd21dfa3b3c7690ecd1d5e3b487568e9f1da43a7479b8f5a1e6a3c5c7ad0f151f063e987c68f7b1f4c3de477d8fa61df23dbc7d30f6d18a63fe86288ec31ff43e0451d8ec2147226fc76109bd1f363b087d08f4b1d843d247958ec21e523d5c7ab0f9d1efe3d587be8e471eac39147a98f9a1ea23d1c7cd0f451c863e687208d8f1fac363476d8fd61db2344c7f90d111f563fb86888f5f1fbc34447a78fea1a22368c7f30d1118a63ea86288a3b1ebc28e44df8f4e137a00ac6d100291b2636480148d8f1b1c00a46c38d8600526d8c0cb1b6138be17d819304fa0cba6aac0eb1aa937fe2218dfe9b0f) (ReplayFast.packedGroup 6 0x20ae27d805700aa014c4158c7b178a2f8a415c05700a620ac5fa83d717d120ae27d882b00ae31f45e28c9c98fb09d411180cd09f606646a44c538cda34dc1634bd3819a088c13a877f02461b64001805a9797127c111881e978b126c43d482b90562f2c1e283cb17892f2e5e580b500ae014c5dd813f06be3a0a5e5c05717a62f2c1ed8bc897a70f2c1e48bd2905720ac02b8c5319620f5c6524c53878a0f2c654482b89f620ac1b08fd29873127c43d4c31968e0f5c59b4bc3968a0f4c59b482b89c204d428544fb816a32ac27d882b07920f2c5e18c31197234242874c31877e0f141e584fb06bb2cf405b80b5014a32a4741835d08d12f0e41583cb07922f0c65584fb18722f0c655882b07960f1402a805318a630c45f68c730fa23252629c4fd026a32ea0f2c3bf03c930e68078cb8905732ac02b882b187230f61eb83db198d30e602b8bfb99aa0f4c664482d84f6359a415ccab00ae20b45e1882b09fa30e40658b4700aa31ec65884fb016a0094664803f17f6371c02d8c5304463afc75485e71ed61a5a5fdc05300ae2fd427e8c390316032c02a8c7b016a1b7c39081bf06a23a0c3e88c9c905b32ac41584fd00a620b40a14bc7844238c2416c3d7195620ac27e84fb077e02dc05a80a500ae11a46168b37105a3aa4741835d86ba33c2416c05700a62fa402a87d118dd20ae02b8cd707ae332a27dc0b500ae1b04415882d178e13ec64f4bc780ae3f4c64d83db193920b636080b507920f2c41684fb1fa63282416cca319c120ae02a882b07920f141e5882d199e014c27f84fb17f630f2416cc8109f631fa415c05700aa20ac63e84fb178d20ae13a8223202a033402b882b0fa2404a415c3df1056065c6a4482b8d7a1ae441690111055405602b805317ea2fdc1ed84fb17e5404e66b84ff187140463fd8d8ca01f04d4287500d863e056a7b5c35d1d0532ce0aa82b9062932ae5e18cab078a0f4c02b8f6b09ea32ca7b5c05702723002655cbc300ae32ac27a81391fca329a661cf6b1b1132ce09c8cb2992f330c7448c96995704e4655500b88d217942d54fe7994e13d46554bcd8c360b1a5e3c05700aa31ec1ed8c789787015c5e18bc71fce2f225e3c0571786402c5e64bc3878a0f245e38bc32017014c27a84fd027d079605b80a508d1078e0f281e30c5140263bb8d6b1a2a35d4004811ea00f14542ec853ca00b16ac2d4851f0a91400e2f385aaa0031e043934fff850235225fdc7d117f53ff63a382ca980332bc1e28ca6970b2e14600816317112e160b2815f17093fee329869c9ff310142e64ff78bd2023421446a186561a827fac37507ed3fce3ee8ff18e8e0b127f7c2031b0d3dbe7b786709fdb004c0028eba9faf0c847eb4feb8eda1b6a7f4c18b0efd3f9e02b83c907a62f027f2c3c907a632927f1c5e71a353dee33082f31ef53f862f386969fbf11b42444ead86e23ab27eec74b05893f6e6e282a299473a0c6514fd98eda0e5264fce83193d3bfe1938efe9faf05540bf4fd58e8e0b1a7e9c0b5014a0aaa7e8c05700aa3f3e28f857e9eaf1a4c7ab4df38dbe1ddc1e48df2865f063419746c58d8a084a7e6c6390c7a07e27e5c2b91f930c7c18a4fc786e20f0c1d14fc583b63f0e14182129f830e9404f82129f7f115c6eccdd90f213ef63b787829f77343c1db4fb988a20eda7dbc5270ba93ed62b58f3c9f6717f4293857a9f6302ac05486ab0c253ebe33286ae9f5b09e40638d749f570644075811e9f5306646c54fa786fe18fa7d2c27b042d3e8e0e786709f4305d477b4f9f889a17141bf840a8eab1ae432a86570ca221ec43f8a6709d61ac4356832906960d341a285eb0c0a17ec4e080bf14d63e84343875508de291426d84d91f3d1d5630d861709a2133c0a383f506021d542da4fa18cae190c7d085db145211940e9850c9f43186c30a86170d121fb43ab8761060216d40a383f509a53e7e51488f508ca3e760e1850c9e030c747804f9b80aa087c01580be9f331f743d9853a9f2f0c7434b4f958cc61ab27c5c5dd1f1534663608d189c4b0fc471283f29f2719842d286749f230e3c7c7c5150a753e3630c861b0f393d66332833f1eb13e2e1c6858f0a753e260d08f149f0f194c3354623871e188a7c2c405084d3de628f8f788f171e2c3dc4f83864e17a4046826a9f0312e424b4e6180ea01cc73041ed8c9207b27bfcc5f078a31827becc5718c616cc6364f7b8d7e19da746ce8d00bd19e626186789ef316742a14f7780ea01c42694f7583aa0db27b9c4d91d953dc62f5869e9edf1f743a38d889edb0b1c7b5c74f0fce19ba7b4c06f003201cc015820d04d93d9e037807304d609942f38f509ecb12d4248474b8f6e1d2a7aec32500de01c47ae41ed83da361a7b1c7dd1ec31d1c6c34f5f80ea01c427584d29ebb07440c04f5b80ea01c47ad479d89160b1c3a7879c9eb711bc26a4f598d761ac22adc55b0c7d3d5e75a826c8eab1f043aa4f558f4e1edc29d4f5384d602bc05182aa9d7b10d475e4f51803200ac1064f4f8d021eb27a6c59110513d1e3a78f468e930abc3a44dad807201746d687c69e9701bc0388f49839606023eac7d509113d1e3f3866c9e8b0a3c0f7821e9e8736bc6df4f4185123cf20fbc93f12660e3449541f583ea07dc31f4f3f80d609cc6c54f3d83ce087a79dc327011d3ce603684370efd))) (q (q (ReplayFast.packedGroup 6 0x140434b43e1816a19cc74190030b560e763268d1886bb0e7405983c506ba05c409d8055182e0e741f080b3079a0f141ae817102760efc05a850515a230d43398e8320060d82282c39d07c202cc1e284fb06ba05c409d80e7183e38b436c8703070613d4619439d87c202cc1e284fb06ba05c4282839d0196039c05a84f50a021ba40c580e70d8e1c1438f81b9037e05941a88e8317291ba60c580cb016a029436387051a2a1c7c36f81bf1b8e0d441558b1504c6311a363c3831d36325a282c18b01960f8405983cd078a13ec1ae80e7077e015427a850109861414363838318e91b1e06580a500aa005c382871f03720574047841f18ee2bcc13190048a0b0d7427a818b09f6039c0598055171a31d40b28d4d07050e760c580cb01ce38b411182750db235dc3818d530fa60e7c1ce8ec487c313ec059817106ba0f141e483e105e23f4c64943e187920f141f08055044631c21f0c0cd0076016c36c83c9078a04ec02a8807103e31c4617839d04ea3fa21aec0b307960f141e48ccd09f60404029813f09fa141405983c507960efc02a8c73199e0d745e58c9482e305c406580b3078a0f2c1f08c9f19510f8602b80b3079230020b8c0b30792015c60084fb02e202cc1e280b500aa2c8c62f8dc71c5a312c6458e8304b634621c1c1991c7505c636c870301660f241e283cb09f6014c6548ca717ce039c2818fe71846127c3e940b380ae02cc0b883831fca140c657438389f6014c0b88101028105c6059805709f605c409d83e082e30efc05b80a5194a0e0c02b805500a604ec7548c310d8e2fd463d80e71c5a1b643818e9b198a34040b88d5518211b1e02b805500a60f5c5f48c6f01ce38b436c870300ae014c5f48e9b197e340427e81711996302c0ca8e8487c330f45fd438386be3f4a1c0c1971ffd078e1ec8b36816713ec02b81e3184a0e0c61080b304be015c5698c808167015c01d8b89018602cc1c086e900f10e0602b805317b6039c3828e9b18563a2461683d3186d02ce02b8b890186014c5ed80e700aa306401d80b3004605745c2815b05f20f846158197050235241108c13049a0e021f0c0230166056c17c80571e660e0660e805500ae30640f0827b0186019c6d387350e721b2437687c7070230b21c1c4fb03c6015c02a8c191c5a1b843a082750446033415141e380ae014c0f1838307c21b1c0c58bf307a62fa2363c4fb019600ec02b80550d8e31e464d822318fd1b1e27d80cb00ae01541e981b90e3e35dc3638e2d18dd1b1e02b8c9087c313ec1c186c707a60f8402b805317d11b1e1c181e309f6015c0298bf307c3039c7e983511b410e0e0f184fb019602cc02b805500a6008c0ae816502be0f8463c8bf31746303c0c5815b05f20e0c12c825118a232246e381db04f6378a1c1c05300ae2fcc02a8c7919360e0c70343e180ae014c1e98be907a6015c02a8c6f09f605741e9816500ae2e7c0f184fb020202940298017011e17a41f0813d00ae2f0c64043e187a6015c3e88c908707015c0118275050209ec6478f33190905de059802302ee40320f1c1e30316014c02b818f17ee13ec080830989ea04fa0f1c4fb0202029400b8ba70e3e078c5eb83091e763bfc40b430997ae35dc065803b00ae0efc02a805306122f8c57a80e70e022edc63d4309819604041df80531b8e300c02b8017004a3ad456f41e389f6032c01d871f1aee016c38e86e708aa040402b805500a620ac0c28ba5100a04fc25184b90986203c409881b0c8e11b432b85950cd61f8c3ed877d0f3e0f84250838b0706039c18486c7171e2a5c0f1482b89f6032c01d871f1aee1c7437383bf016e02945d5882b1bfa01ea415c6930d2a015c05a805517362e3c716882b172d2eae0598057004605748068b84974f13ec06580b300ae008c0dc815d17ae2e140ad831f174b015c27d8bd702ca2e6c08083bf180e2e7c1eb83d9174a2e9c27a86731755301e0298057152a1a5c280813e97af057402b8101077e02940298017011e10745eb8c07166e300a603c0a5002e023c20e805707ae301c3178b4709ea133a603c101077e014c601cbb7027d2f5e0ae815f019600ec059805700aa014c011825504c20c7c0ad8c0d180630246058c0717ae0dcc6e380e7179e1b6a184c16506112f3e03581e10d8d0c26062807a82e302cc01181710612056a5e4c1651cb52f06029813e977f150c5ddc63909292ee62fd8580976f140434b80b7014a107c2344bab8d1a328c2864ba99a2a0482415c3611d0513ee415805700aa2ea427d8c6102722eda27dcba9105613ec02b8bcf1782140c2808bc9031e2eac5dd8b250d2e0c9c0118017097204625d5c05700a604e45d58bb915520d846554bb980ae014c5d58bbf019602d47418e07177132ae3e88bb89793015c5d9813918492f065e083d3175220ac02b8caf02722f2263fce4b00b52f3e5e083d907a62ea441583bf195631fc02b8bc9179e19cc6514cab97820f4c1df80b7014a015c6008ca58bd211a2651c0b7014a402a5e0c0571752329441581391781328628f854298731f8c3384ba9878a13ec4158c3900a62f9c09c8ba8993f140c6114c9d8f2e1232640cfd306c30d8473e4bbf80aa015c5db827505022ee45df83591fa531fe09c882a8daf1b5c3384c7d8e9e0b2a5e2c6570cdd20ae029882b078a0f2c5f684fb1872) (ReplayFast.packedGroup 6 0xdec1de4cc58c8a3312673c66f19ce1a7a801cce51ee1303e3218c0e9fe7350c3b9467785ea19da784c5e50a852a2e33e867f15153b6e225840a9a430e2c690476b83ba1b2439a8da68d871b0c3b583969dab147c2a347d58cae3b6a30cc6190fa93b2e326851f1e111b5e76a874f058a188430d8eca891b1b5c246402180e200847e14fed857e0c4a7f4c6430f593f767ee890e9fcf06840bf4fe5921e16544bb4fdd8b1a266a606c64318193f0e18a831700e60afa42ec0b310b90afe15f82c100693efe038806f03053cc629281f89dab1f9c76a4f038a3217b47818f309f5b045425d8496995f11ac3138cae9f4f15fc2be845107693e962f28f78995f32bc24a4f9982aa0d1615c834506293e4615c834506253d5e28f85830a8d3cee2f285489df3128c77c4c2f985e18543108f6c9e5f33dc3ee86251fe13c9630d8fdc9e4704042518f21990219c277cc115092d3bde333852b0c7d30be3218c2e9da7190c7654ec98caa195c5344ec58c863b4a666c63b062530be66686d10c3630ba75cc66f03f6320275bc2b906820c4a75ac46f009e1252754c6490f591b5636a866c86370ae418d4cf58bb233d47c747b58f6a3e3a745c74f1d151d960d887649d1f17b432c869c9d17186c1624e85846209b273ec62b0c5a15ea73dcb731cb7127c5bd4e4b873e162c2548e4a9cb3055c1a484d10c6a1ac2725c66f0fc639163de85569c6306c476c4c718a3217b46384d35865234d2716c67d0ca6333270dc4cd0c7d1f5632387d49b430c840aa8da09c0f163c5f54cd78caa335a6f9c1d50a152f561908bd486fb0df47d34c7d98fa1a226f1c5190bda16d26d0c4d10c5e1a5a6cbc31d05720cd418a4d7d821232426a6c04d011d232647784dd14411ee64e884dd11910b263dc87bb0e9e1e6c6a682c89acf11042834c919f1a324247cc6530cae23e26a6c627091d34de06d808e9a5304247c68cbe99e311dc0ac84d099c311042054cd78b0a19b266ac3450cca1ac2608cc11091d33363248eca99970ddc224840a999317643d64cc786860c4a662c67f0a2a17643da853c997f32043374c85990a1eba65dcd370ce11cce088873298ef0c8c63b4c199d32142a35bc6b71831218e0598862997340142a54cb1828e3b3a657c101058d32ae0d883569953192c35e8696994f17647644ca58d723e52651c6bb0d5932860848c9a83e707cc72347498d0219243a44c9f865636346948e469937362469b8d8c9867198c2c0480198662002500c4a70956280264bc4a70956280a64ac4a71321324e0fd8548992319bc609c7dd0e8e1e5c6094c8f9fe619c2615c67d18552f363d686d10fba349c5e6866c8b37166c6504c8b8bda2832644c5ed14a532162f6899a99033ff43ee4c7f81aa1bc263dc5911c35311e2368c4698f3007c10647e588da1f9263bc64b1df131d676781f31b0d31ce3fd866e98e30e7c2ab45bd8a3217b42de4c6f86562702628c6571329312e1c78d20988f04243f2c6570fc930f63a782c6986f082c2a44c338fbe3632618c9070212296a617cd27058d26263218647131130b60ce80be98571eb43ee8d8c984b19f43d687dd1f0d308e3298cf698430a1c1554c1f83de0a3c1254c1d87ca16042d14c198cbe1ac260bc9030bb223ea609c48b1823189c1634c0f8cfa194c7654c0d9b1e19c2605c88f0bb2220a4cfc67d0cfe267a604c9970bb22672603c0cf1f7d300e0628e589803031c6cb423b832608ea367c43b0d9d0f862c283e097f71a447ab4bf7819e37ca5fac0671f592fce06581b897e3066475c433384fa0cca5f7c2811d1515ce22885728ffb033c3fe46ed8bc61bb2021c04300f92fb60ca814a97d717647c84be98b0a3c8a064c0c91c892f9e0708f2497cb0a2c797404180823ada5f1c0c91cf508d613e82348feb034c3fa43fd886a0ff25f0c27f1af91fae32187ea8e0310b43804bdb851a34223e3c0c30f8d2e9635d8ba497b315543624bd782aa134a5eac1551797134431e8318979301a40358ece9787114c14980be976f125408082ca97570ae41744ba7896a3bd25d2c33f1f5d2e8e017801b04191bd637a8001001a3aaa5cfc5210bbe15125cdc0cd0d892e5e31e82ec972b351c02e4b8f86e20e9a5c6c44d0526172430646c59fda1b125c4c1e11f492e0635c86b0952f013c08c4a07940e29e42ee8a36940f176c2ec8a2e9253197432b865b150920ae333851f0af5207e126831890370e441c78928902f282c7908a069027076c1408210901f11bc268480583523bda3bec52b00691c061b9840f07ed0f462b18fb8809301241e88537072d182e747834e8c13182405e860a8ddb091413346e983920c9435d83668d9f01a424c81950d9e3f1a27dc5dd0a750f8632a85131f3219b21aec5dd19ed05de28985850cda1f743d987d70d0614ea0b8c5551f8502ce0b8835d0166014c1e583c517d905c61ae8171016613ec1df86e9078a05dc1f0803b09ea140c02980b7014a2edc5ec8bef1702032c0c78dfd17910f860298aba82ef0f1427a850300a605dc1f0818f17dd0f860298bd882ef0f14281805302ee2f620f2c6d900b505de1e683c509ea0efc02a8053019607945f78be117e22e0421d83e102ee2f945ea82751c5a01a438941e5819600ec5e4840d03c91ba6059835d00a60f141e48bea8d8f062c06881228a0b)) (q (ReplayFast.packedGroup 6 0x23d287ec94d0c9629c4326859114c543ee345846721f3074c287508f808e423a87bc62f1cdd43d624e849b169143ce33382eea1e3178c29385cea1df080c42a4cbb820236242518cba900b135440284cea1db090468e50eb8bf615ea874c2030ef941562fd8ba49e57114c7954bd7880a2f5a62dc45308963ac2624c1a920a9310e621822304423122621cc430452316a158c2b1058d439e06682731c291a5634a8180a1cb079c75f4dc5a17e08a46e2473388de0ae40ac8732a1c7193c34b4fbd86e60fe47de8396a1c3386c18c50df8bca152a86ec0ef01e61342835c073052641aa86dc28104292f6621e8bd8a1b3030c02f50d78c12183422986b0a1ab0a4c12550d388860eea637c50701be142a5ffc64709b61eb25c3c9e118de29ca5c1cb8302c6057c5c34b83970605945ff4baf96e62ecc0b08baea1a30f0c1b881e1087a34aa867d0d1219e256a868d0d112a616144ab50d18b1a164453a50cf94f6162454045938b2629ea85fc03d217d43361178062a19700f402e50c9843e0b6c0f850c7807201e2862c0a908d1430e0d3830f1d2937166e282a0a183110423450bf8452016a85ec375086a0e9285dc03900b942e605380bb08d142de1fa84ce9b3f062c6cf811ca16b076c10950b38bce150a858c44906ee0ef2857cec7074a42b600680131b9542362ef908ca15710fc2fc50a9880a1352853c4eb09a13cbe25c8a509acf13a46b384ce9da7136c769477d9e5e185c3be4f2f9e5e19b2852c10909b63242851c42d08b11a7632a85ed0d390dfe31c84d109aa0dfc76d50a18812133a84fc2f103920d8a84ec4c10a1119d632184dd185512fe35e84bf0ce941ee253907b1dcd2e6e13a8b9aa137176c49c4d5f833a01c406f8d5e9a9f06846a75063807603a40af80cb0292418c02e4049881e012284cc2cf05b6402a84bc1990936412a7e3c43b1f8d4256039828f017d424e21a8375074542460748189029139e61eb84131cf12fce0c78bf2821b00ec086508f86e20f0c24283949bbb17246ee508d8a42173a840d0810ec5422e066805e9987195c66150898bce3de23f4c0cb0fd200ec5ca46a98c6e18d40aa8ee906421aa2843c155062b0c8418a5085887a076c69550838b92102a840c75306030abc180507f819606dc6bd805c995f1d1c34082af195e18a2788cf1100bd41f624f87d2a0f71f743cb8fde9b93015c02a80530cce372431d82ee9da30c7c7684ed78bc63b5a83cc57720610cce0c98332a0ef023475045b58bb216d2806c5d920193e3e2f48c368ddb17647c740c7863e1bb2021c0c700853e162f08f8497cf0f945f34041818a010233cc6610d7a0bd433c41778c8a05da6e8c18d1ba134ae2aa8d2b02e141d60c5904aa0e70f4c01f805c9d571cac36f8bf780b6001410947d397ee0f2468a87d30022000c755507185520a9c05f50698d7241a2837c6630c0e1aba836c1091b11348626c8d20a0d7037c6c04317847a0c5a0e7c1cf0cd93cae1468f2a9be712e46f9506989d614327c3ca870bb628ea3fdc7fb1f0d419e0378075084d39be038807509a90086190807100e602b40578e6f004141962918542a0c71c3c36d45758aea18fa830c32503a206126e4c6670afd054e0a9810f030529a66e486d4925324a45345053828e414a82fc2af19a1045608a8f80a0bb12e466c42018402361a82dc4710929416603880730631415e3478184999f044c0284cc1999e330282ac1af0629414e1188ef099a30cac1804915922a136448b4ccf999e1a6c668503382a640ca828c287051a173a064c045019130963218c24a09f148c2a4504d80121dfa825c0e7023d4126148824aa08f16cc11b48458a4221124c4c64913114116174813305dd410e14a821e8c270a64309414d829a05fc0cf80fea0830cac1ab503f8802108281ec14f09a140d633390350c7d40ee01d805ca0730bb407c863ea06b0aec81a4845908a173a81ac2bd006940c614b821e99cf194c673502f991a088c6354ffb89c220025e5c9bd1b0e262a432c08d084914260e5850885ff0cac17f4863845e089c62c48559ec63632422c5210bc6150c2f185210ba611347fd8bcb041608242f58583206218447bc85e3064e32a403a884510c6102481a484580ea102481a80b310ca21548178844a06b0c9c0e18035206a054c81bc081030140d605f814f09da00d4819c47709a140c62f185210ba6193419386971ff6082c10480b520613b263368d8d1d9129a632a8a68a06301d4204803502a611dc26884ff021e05fa817c32b0fd53fee193826d04ce02047054f738c86129c7b94bcb864e14842f182450b9e0ce40aa8bcb062e0a6435581af1cdd20064008ffa867309147804337866e0ce2816c5e31a3140ae23a840a9403194c3228cf5090230aa4fbca0113ee12a45214f8b8a2a3e2a814c653204f195c53950238462408a812c15509a9408e1fa85baa043141c28784ef038516d628a85b48b0f161c540501f8b1e1644498501d8cce15f280dc67d0cfe29624f8c39113e140663c0878e93e30e3c4f84e1388c2384a792c46508ba02fa3becf250a7914a6294877c8de3034c3784c738ca631ca5dbcd27176d405e0aa8d9698731edc61c501586423e62271ce150f52138a044c0890309404e0a3817ea01f1e04380500d8a2a16da3dac67f0f6909a602b8268a017) (ReplayFast.packedGroup 6 0x443fc809b04fa2dbc171811d16bd1fe63fc877f222b2d7c0c682e316dd165e0708b77007a15ac5be83dd22ce15340fd86d90dc2354c3df919b16ce15ac5be822d07ba44542cb519b83ba09ec1108212a32b03845bb9199018246545b380a9233a2dcc8cd821ea33b03745b1818b00d603845bb80c107921f4c24f90cb16f61b646bb877f21b609fc5b78ddf16fd466e01980ab07794666216842f232f2dd48588b72a32b09ec5e3516f831e45bc5b15193877e03045bb83e5219a2df28c8c5c909a9004e0088013023e352c109518f8eee1de468a8d41023e003c1094ba997521dda8c6cb63123a03040a282d905aa2d9c5b78281031a1dfc5e3806b23172d948c4c24d16d1461e1e483cb16ee13d45bc518585f2460e0ae815aa30303845bb80c116e241cc36c87690e0145fe0c682770efd436e035827d1ae924766a2891d1bf304bc5b64d4582662db2493cd450429248e13a827b16d637e45b4491d88562a3c0a282d905ba0b4416a8b6716de248c48e822716ee2df4217843316e62dfc2b1900a924702542158b79151e051416e82d105aa2dbc48e8b77085e0f6c5b9806320161b642a690da923b2d8c093805316f245fc05180a901c22dac0a2835305b20bc417a8b670446249c49184a919da24728bfc12700a602542158b79151e051416c82dd05a22d9c8bf8b7320160dec2a68e4307ca2dc45be8dbf044e1b6486dcd5321b545fe04a809f08560f2c21a843d16ea2dfc03a80bf05260a345b48b6b03c2088c8bec21122f735140315179844245de5b682d916cd45d602d9173807e2dc28b8c2d916bd45be1e48b6b01aa08a401e805f0dc21d0436c8771226a2dfc229844d16f62dd4849849f09322d7c8b6c13116f144d65b58229226945ae1ac8b6c9cb7342c72d516986be2db28b3c0cf00bd459606a845a9e7f45445b380d50f9235ac3d5843d22ba15347a28f3d16d20a5479f8b6f22c7065c8b0cb5f22bf0b645b6515d8e861f3a8adc2d316d945666868b72a2af307c18791559aaa2d828a9c06b00da2da45ba84411e29079610a86cb1aa600040f241718aaa10f46b58729074a004c0b8515181aa0a0c111914f87922f628a6c3c516e1452e2658b74a1eb154474690f4a293112402b8551044a3c545b4882d1aa61b648a3ceb316e145162d6840aa287066c0c98b7b09962d82746c00100163a328a0cd0d16e944fe6a48b5ea27b1d0c1d2513b89962d840c9819122732dbc1718b5ea26f3d145b443c7845e0f1c89ac27901aa0a8a3a1c37116e10f1e1e380d5085e39d43a1513396da44c609983cb16f115862aa8371087a0eaa2adc5610ab544be1938081030944b606581b6a2570c7c6634bd1a2562f442098b76a25710542078b749bb3033c6ec911ca25311448944e178c9a385a894d0790aee00cc1de4fb780d63eda893c1792245449624e81769baf375c3e74dad818636b2891c04b02314486207911d0b66447e3c7878107f1447620790a293e71a6c4f950f58506089c3ba447b819e0f6c23d4947927e255425389469583127424c8ac095532af45a38aa921ea05da6ccc451077927fe25389fe88b3366422c511b9e8a3d041365119883a332a88bc123201240be00883a29ee7310c626822118d5310e113822d188130fe0e3850a90c7218c8174893878a30d2443c0fb02b521fe61f8c4290e7136c26e8a1a9057183c415486b8cae3dca33bd1171eb619dc4438bb9108221cc435889309b2176c7af889f10fe129c71651178bd2419a7a6c46d094e122a443c8871e9a19da7dbc27d0d9939862f18e6099fb17a467e4f7b805a0ef27b3c07500e63eda44cce630ba119de05780a311323dec33b82ab1ecd19de33085830d1e19da7bdc5831ef530fe113822f045a30fa82cc5e520cd2ebe15c9058970b2e145d7511596ca14dc5b8511380e601c415c8d1ca22305840dc431b80e601c418d50eb8cc6149c875510d8b22080c6408d8c97772eec79d4c3d8cfe176c26e87ac8f771bb467a87bb0c3630f287fc31f04a20a2c18c81a7017d43f634390e98b2243a27f8c31f1f8609047f6450188de1244280903e9f8700d40ac8fc2986f0ffc27484ce8583091416081591a392ee603980751c9d291e2f38c369457091418f80c704da036404749518a4a082479d41038566040c163494f87221bb24a4c94916a1252e1e98b4092930f245a5493582620baa47bc7b30a7f3fc4312853e82ef443487f8176915317743be47b5819e033458c478b9bde15f2320c8fd040622ba23dc05d083339d437141779322443408490fd0d1605dc45488f7148e12ac10188d11c2644420bbc10109464434241848521fa193434584191dfe143c53181010946051409f82d9221a120c23d848521fa18b4315864b0c82080c4a7893509561774496817718561ed4881894912a22ee44a544198d26061403b864d0d16192c20c8e130b562d0220cc64d14c6128c345850f08aa192c20c9111145510662ee84190f161502888c77d0bba28a2887c625058944363278a44a217193432585aa8f431dc43d051099c0a424a860c41d01b64302161c1d10a1505de28986550cda05dc3ee82c30f6614fa883c1db220b09d4109510387ca2d02880c0cf20e523de32588f6948f1934880898c932717643da48f79326192c3278a47021223da880c10911e543fe4c881cb0212)))) (q (q (ReplayFast.packedGroup 6 0xf445ba471580b22dbc0d38b6100d206845b180cb035e2dec0d58b5f0dfe00345b381870876127c1c18bd31c0234545b5827b0dbe2da46e385f3849a2d92090c3bf07ca2dc45b9803f172a0e0a02cc3a716fa00345b3818701720a0402c8b5f034a06b40cf8b6116f62d8c03480cb02422dac2f987150e3606fa38ac1871e721dfc5ba843f08762dfc5b983e507a30ddc1e845f386a23a0a090c05916be067c5b180cb001a2d9c0c3822306a606fc02c8b5f033e2d8c06581a516c201a40d68b7b001a2d9c14081870e361c843bf8eab0876153471d8b7280b300345b38281030e02e454785f30ebe01640908b6116c606a406587d116f62f1c5b5849b16da2d947b58b7904b614122f9c00d16ce0a040c380bb01721c2468a87151a82204c110822316ca2dac5b68e831a1209341a88b6316d20cc4065806b03c22e2434c85f30a9a340c5bf4813801a2d9c0c38fff102637ec0668de7a32a2d925f7c24d16d50e9e0068b67044e0e9c0658b63033e06740d08b5f16c22dbc02c8bef1a2a001436f8596874f39740068b67044e061c1d38b730aa60f34857828116de379c6a3cd4700c50e9e87a8b75001a2d9c113907916f639741d391559b7e2dc21d3c06d001a2d9c36c8d770e063cd41d38b6ea1eb00345b382271cba061c68683bf16e200fc87a8b7f22f209ec5b485c922a945e60068b67030e34ec0348b61034a44fa87ac227050643d28aac461199507d60fa824a9cbb00345b38227233a025483c8b7b08762dcc72e90bf8db2018a83cc00d16ce061c0d681af16be3ffc5b74e5d9aa6027c0068b671cba153410a4e5d812a00345b381871cba2dbc71d8b7b035a3ffc5af4e5d835e2dec71dc43721622dd2701c3e321a5379e0c381ab034e06bc5af86ff1c762dea152c2790549341e06690be8b2f46740304059833e067402c43a78356069c02cd15516bd00368af800c809315ac10f400d96be00340c380b9074e032c0248b7900b2048468a86df00c6016c1ef83cb007a2df45b98fb516c90e9e0e38b62809300340658d0716fe0e9c0f38b65007a016c36c86e10e061d042cb8b6f009236ac72e4597830e069c2cb86ff023d341e06581872132341c0008003007a1b345b2827904fe4652683c00d0196061c683805b001236ba683c00d030e032c6e68d3b16c20a140d38b6e80b3003405c8b79093612745bd8b730352068c8da8b6116c62df40658fb51b9a00f45b2400d830e02e40068f3d1e8a2d948d98b69045245e45bf806b04fe2dac5af8b6d20f20b4c7418e0316ee2d8c8cc80cf033a1bfc366400d9a0e2df40c3854d0aca15ac5bf8b73087a00345af81ab034a06b40cf8b6f16c22dec5b182850d3601a40658de6801b341c5be856516fe15ac5b9843d001a2dec0d781a300b141e65b6822916d60d7c1ac80599c062d8a006cb73093e2dfc2a6818702421c2c3bd83a90756016400680110d9a0a148d74d07814e02e41178b6d16d60b641698b5f0092341c5b143a78172087c2b29079074e2dca8dac1ad035e068c8da8b5e874f2df40938b5f074e127c5bd81af034646d60248b62874f02e40938b5f16fa087c2a6818702421c2c68a877b0dbe0f340308007074d2e3e5c78b70a3672d9411682291cbb2df472e8b6a89cf12647e384e70f521dda84cc43d086610e45b98b7716ea40261f18d0c8753127c1d4433386662da2701c04916fa032c5b780bb151e380c5b2822916d62db472e8b7f20122dcc2b590989cbb02ec05380b90aca0aac3068f4506463972804c187050a10f4804849f16f606a45b086ff229301a43665009a01235740358e53801a2da41d5854d1e89380e0248b7d019602e47da8f3d16e615342b28b7f087a1bd67568b708093032c5b781871c062dfc024822d16ca46cc5b986f516f606a437f8e528093380c5bf80cb030e45245b2803d1b9a016c5b086d90db606a4381876d16f6048408e849f093600445b98b790aee3c9c85883e316e22dd40248b76a293380c5bf80cb16de46cc5b983cd0dea018c5bd86d903521c0c8aa504da17e2d92701c0cb22922d840d48b7b087e380c0c38b711b7e3d0c82686d88e5b032c1a9822f0e5a0cc28d9c0b90aee3cf237ac0cb030e0f3424f843b0dea09dc13e9195a3122daa8a4c0eb030e394e7a18b709c07024c13f828504f22da45b78b6b0356069c5af8b61049a2d9401e822d1b991f3602b8677017e3c54138829505162da45b38b6b03c2380c109872f0f9a394c2d9914916e9396e215844316ee0f74067845a8b2f07bc5b481e716ca00ac01291950aee165c72d8b72a32b07bc5b481e716ca00cc01580251b322dcc24f849d16f62de4685919509f213d407151b18cee46b48d7d15b16dd46b613b828516d62dfc07084471bdd46ae09d8b62a353065c86d4e1f9c3e2db28d3cf4122f22d928d2c42d23470dcc1fc51a1852e1144306519f801204728cec3d916e1380e33b85530aa22dcc7018b7ea3370bec0a54e3d832e002c6ba81230e52003c10b400b8012002c71e50b5844242d288ac3530efe1c6c6c5871505b20cbc7178b5f05f22d84366912d01ca460a3fcc18b2229165e2bb8b730aca2df4060803d079a08b402f86d90dc2165c3a08b6b054709cc151459781c22ddc2cb842f08662dcc2bb8b7e8b2f03745b180e116ee030438187710a9a01ac2cb8b730f9e) (q (ReplayFast.packedGroup 6 0x2db48af8b670aaa03d45b080690132064c6ba8d771ad644c41e84579887a10e48cb457196fe03d401880230052003411a8571086610f45bb8b7319da390a2b8c5ad0a9a2dfc5b0819300d202646c58e150f561c1c39085f90d362dec2b885e318b515c60c980e5004600a400680bf03a6052c5b1832b037d08d607a8b6103260ca48af8b6701ee00bc2b78b6903c20bec11a80e50e6e1c1c0a5456f9f92092a183c5710af218fa04cc56f16fe026454782bd0c1e11dc183460f813209c4017821e8aeb178c758456f850a2dbc8ad8098869f047c68b9092860f15bc2ba409984e200c400d802300522d9c141828104ea09ec5bf8b6f16d62da44918b7701320d3c15f830f060e1aac40f8b650c1e183401e82210d4e11dc2a6809f01262a3c31f856d0ab62dcc5be83c91d7a301c5ba840d1f3d1aae5b3827b16d20a045b7834f061e0a0c5bf847723210d3e5b3827516d60034014827101320a045b7802317ca2d8c05f892316ee09ec5b4828316fe027c0498031005e2a3c12582a91dca0af4355904d0bf62dec07c8d9916be41f45b9409996ce09ec5b4827516d60a045b7828316fe024c13880e5005e003454780990e2e353c1a7824b057a2d8c1a883590b8e40e41738d9f16bd1c5e1418b7f089a2dd42298b7b0046248c5bb827b16d20a045b780e505f20c3c5b08bed0e2e1e1c388c70116e102661418b7f089a2dd42288b7306ea114c5bd827b16d209d45b5828116de026413880e5005e1804125824d05f20c3c5b28b6103b62fb4388803d0d91248e1418b7f001a111c491504d8d4e171c31f504783360b545b74f1d8332063c5af8df916c51d7e21880cf0ebd085e01983bd216236641dc842b16ea2dfc10b8b6703de2da42d98b711e3a0dcc88f87f69cbb06640cd9138842f10ac10b4d05831e341272dc5510506089c109872f0f2a396a10bc3bf16e23c741b9803f0fee301c3c782210f022d941fc81e90b662da20ecc5eb03b200cc2a6852b0cce086c2be8b670506085c6a986d9205e39745bb502f87ca390a807c5a3219e2df27b5c433087a10e45bb8b7316ea01d43ec472d851a02fc15584531eb10cc634c8b63031603040518b6b052e00340718b6d05a62dbc8d683530e5a0cc45be875b0aca35dc755cf3d209936c60c580e500061bfc8c18db08023065c6bb80cf21b62da436c8771001200443bf828116ce3d142a685770f9e2dca736c197019e397436c8d770ee21c0c08e8009002238ec5bf912916e610bc3e790db0a9a44da72ec0cf0355001e0cb80cf0002001c001803d023a2d9438587051e821dec2a687cf16e615dc5bf8e3b88660a146ba4da796d201ac36c877f16da34265b7819716be06345e7c12f16c506de36c87710db60efc74483e516de2dcc5b8828106e209345b481e1179e03940db828d16fe10f42aa83a4836f09345b48e8916de1b7c39086d90e6200347418d0906a22d8c6d38235031a0be45b09183036d3806111908a8ac315845b84d81851a36026d2c371087a0f0c2a683a50ef61b8c01f8d6916c636945b38d591bf7088c5b54da5807e0dc421e83c30a9a0e943bd86e31b4a2dac6ebc0cd00b9371e86d8b689b4b0f0c01f8d691b4a2d8a6b4c0cb00b935662a68b67050635641108b6d16ca09345b481e1025e2d7c5b8849d042e35a42b04d5996ce2db4684828716d243445b84bc7978e066c0c78b6f16c645ac7364bc78792033c21e827f00d638543bf86fb1a2a1b643bd8bc71ab215545b38f4116ca00f402f91a716be127c6b7d02f07053566035827f087a033c37d877b0efe1b641e48dd6978f033c37d877b0efe1b641e4854d1bad2e561e08d6e902709fc823423b8a9a08ec5b3828905560c8c88d85e70b460bcc5b6423b8a9a10bc067800d0aaa2dfc229828d0c1a340c6ef85ad0d322dbc3f98df5017e2da403881e104762d823f9c28100a62d7c0cb8fd306a20cc43ad8db90e0a467c70a43a79e8a2d9a0d6c06b0e7506a6807878e80b335045c4400d801a01645bb81a187a62dc2006c05916ee033c006843116f606b40d48b5f16c2355405dcd150dbe06aa006c05916ee033c0068069000200245b081a5034e2d7c5b78b951d3500360d08b6300b22ddc067800d16ce02ec5be822720f22dec03186e30f2a1fd205dc05916ee033c05d8b73001a2d9c1d38b7f0ac62dc43f9827b16d22e348398bd11c991fce5b8805916ee033c0c3875f9aea1c566bb9072874f01645bb80cf001a2d9c0c38283066735d46bb81aba0e62dc20d0c05916ee033c0068b67030e067c0ce81a10e2a2d7a05dc05916ee00345b38187017602e421783a716be06ac0d2819f16de2d845b1828100d2034c6ba8e150efe35ac6dc878d0792115c3af8b7f227a1534308869916e22f445c683328ebf01645bb83c9001a2d9c1d38b5f033e2d8c069842f034a2d84034818703562dbc1408d751aee35ac2aa83d19ab201721d3c05916ee10bc0068b67030e0e9c5b180d307a2127c5bd81af03521c565b78b610dfe0a048a443d180b22ddc1d38b63085e034c3e943a780b22ddc217800d16ce06740d181a116c22dec5b780cf093e1fca090c43b07a22dca02cc00d16ce061c1d38b7d00b22dbc0d081ab034e06bc5b18b5f16c21bfc5bd80cb00d2048438a8b7307a22db47448b6b16e209d4111803f1a750f4621f843716fe) (ReplayFast.packedGroup 6 0xa411183ab03162d8c706915116ed016611282e516ce03e45b980f716be026402c836b16fe155471e8b6f05160a445b58b69044620b4397877b0ac1016611282e516ce03e45b980f716be039404880cd16d60a34143811f16fe2da4384855500b10dae11280f716be0264072829905262dbc5b481971a6508961728b6700162dec07c8b73044a03340178b6b051a0a1c5bf8b690aaa2e2480084e4844b03e45b980f716be12745bc800b16f608940c584f916c508960058b7b09922d8411280f706d62d7a2bccd3f17110b960058b7b05ca0a3c5b4829716fe01ac04c828916d6033407b8b5f052a2dbc0cb86fb0f0e13962648b6101f22dcc26583fd16e90b9607b8b5f00162dec017809901ca0b943668197235d0b960058b7b09922d84112c06d229500be0118029001a030406780bf088a2dda005c00b16ce089414a80f716be066407c8b73093e13245b080fd01f602640728a8f005e048c035806d16d22dd41878c1f0b960b9431f402f805e1392112c00b16ce00bc11280cd16d60a24272c5790a9a087a112cb6f044a03e45b980e501ee2d7c1c1870500162d9c0cc849f09922d8407d80990246436c5b4828f0dba2dfc17586650d362202112c0f916e6039407b8b5f07061c2c3bd870500162d9c0cc849f0132089409190db1ca508962648b6101fa2a3c0668b6b051243242a6857880171aac5b580f916e613945bf8555044a03dc5af8199093e026407285790016048a112c0f916e603dc5af80e5050e2da411283828eeb38f45b78b6d06b2366a272c6ab16d603dc5af819901f22dcc24f809901ca0a3427281230dbb13245b0802f00d601b45b486dd16e91cde2e490d48e1f155411183aa8d57033407b8b5f033203e45b9849f09922d8404c802f04460eac2aa8b7f0d5601ac0368b6916ea0a4c36ec5c902b2092a355c0f716be02640cc80f91b9e2dca1d5cec7215a0eaa2fccddf16f515e607c8b7301ee2d7c07280230052003406080cf017e2ddc222844116f62fc45ba44c9828e03dc15e847701fd0dae07280990d9906ae2218b7682e300fc6ec914a81f303e42278b7b01ee2d7c215819908862ddc06780e5013211245ba806d0d9903e601883b502e2345436f836b16ce03e45b580cd02962ddc06681aa82970f948aa8b7c81f300bc00680f90512052a1b5c1711a2a1b7c3848d41077e02641b584c916d6025407c44c9877e0264183822716fa0f940d58b76860f0c1c02f436b84463804183c005042105c61df80f716be00c40068a8f060e2dbc1b58091013a062c0c880f916c62d845b580fb01fa05c45b38223077a13242b68b771e322dfc1f287cd16f9132604c8031077a153410a8e750e5d05c614a817086d703dc5af80e502390c1e07b8b5f01ca3a6a11ac8271bb5064e1138e8d0d9503e607b8b5f013203940188193051a0a24145828716fe2d9c5b78b69032e01ac07c8d75019e2ddc1da83e516fa15445c48d410e123a6a112cd4b1711064e07b8b5f0132039401880230052003454780bf0fb2030406e8b7716c6062c08e86cd1a2a01a400086df16c2017407d80fd077e0f746898b7c82e303dc5af802f151e06640c88b7b16c2132407d8307043d052e7b58b7f0aee087a07cc7291c662e2207bc03102962dfc07b85f9046a052c5bf828d16d60a5c5b3822305322dbc066809916da44c409780630dba2d8a07bc23502962dfc14b8b6705262da40f0828d16d60a645b780f516c203e407b8099151e15342ad8b7d044a1aac1b582128297064c11a80f516c201a407c80f701322a3c0b88b6b050e0a245b48b6702961c9c2bc854d105a089c5be870f1a222dca387c43d0de6032c5b18d5922d915e60a580f516c2064c03480990af21bcc17dcb6d01962f3a0a5c0f516c208d40b88b6b05162dbc1438b6905f6064c072870f029505c68bb822302e11c5e6d58b6e8e2345cc6ed4171819a02640188171086610f45bb8b73205e2dc45be87079fb63aca0b8c0cd032603d45b08069013235d411a80bd00621c1c5b9913302e11c1e1de83b50a9a0efc3ba4193846a02f405480f516c203e407b80990062008c0148091013a06540c4819316f62d8c5b78d0b17ca0a545bf8b6b16ce088c3838b73230e2f62383c00d151e1f345be8d110779183e7448b6c846b08d42b8cb6f05aa2db211ac5710e0e08d407a8b61065203e407b802f0d56183c5b446ab832603948cd460fa32215ba2fccd9916e515c611a84e501ea2d840c9806901f203dc04c8a8f1c2a15c4217842d16e62dd42b690b08ae300c407b80f9046a1b7c07a8b61032601a404c915f16ce139470a80290046003421580bf0ae22dec3958329005e2a3c5bb8e0f16d6088c2fc8b73086a2dd4307854d105a2da42e4856e8c1f183430885c50d4a18fa2fcca8f0ada464c7dc4571951e10c421d8b7716e603842b68fb923262daa272c0230052003406080cf017e111c5bb423581ea2d840c9832922be2d9c07b8099004600a4017800d16fe08d406080cf017e2ddc221844508822dcc5bd8b750aaa1a6c27287cb0f0a42ac1fe85ad0ade2da2272c0cf16ee11145bd80950f52139211acb7f0ae203d45b080690132064c8af8b670af21bec3c38d8b0f5600c42fc8b7b046a15542a88b7316fa42c48178b750e222dda11ac69b013242ac2d682348bf315e40188e5516e6))) (q (q (ReplayFast.packedGroup 6 0x2dd436680370436343a366c2890cee00343ec8b7707ba1b3238bc677001a1c5c5b386c705123d045b282fb0e562dcc3ec85cb16ed07c60f8821e8e570f3401e842b1d7a017c5ba86d908961dc45bd83a922c11c5e37d8b7f0cee0034091c7171bea02fc5b48123105a354c36c919d00c51c5e141842b05f61c245b98e5b03c22da412681db16c91c261e686c485f70bec00946fb8cee003414686fb017d1bfe113822d16ce3d045b246fb801a19dc02c8b77089a2dd42288b731bc21dec37183dd019e45cc02e435b86b62d8a2f9c5f316d50c1e13c8d7483df10bc1e08e2a81f32dcc5b38275019e10ac8a88b7f089a114c5ba8b7b00da0f2407c8d8b0efe350436c830681f3063c0cc8b6316be03e4849877b0dc6018a0d6c29b16fe114c5bd80cf0856079c0f78b6516d209cc8b781ac8dbb2dac066845108922dfc5ba821f03ce07bc5b28b6904563c5a2e5cf4116ca00f42e5844916ea01245be83dd045a1b366ec8b708093085c02445cb8b9600347cd432f889e0ef41978b7907b6033c019836f06ee2dc45ba842d1e8a40c45b4912116fd0cbe227832f1ca22dc41de90b107ce00fc0168b7516fa1b1c5b5822f1bb11b1e00685cb1bdd04860908b6c865f0efc1ee86cd16f904860908b6b051209f403587f90196015400682d90ac22d7c5bb832f1aba3edc37f80711c3a1f6473d432f81c20a24006842b1ed637bc0178b7e824309f403587f90196003414d8673045e2db45be9115065e45cc02e812116e10cbe1a986d90d8e1d6417c832e82430efc1e2812116e62dec366c56b1ca11b1e005800d0db21b7c3ac87211c5e44b48c18b608ce71fe45b580cd001a456c5b783530ce62db416c8b5f22ea36c46d74673819a0be4197875b1aee45d22e5c0e10b2f2ddc2bacb6d0ac30b641698b5f1cda2dba272c223019a35dc03144c996be065c89f40b3887a2de413c80cd079602cc5b4806b07562d9c1118bd887572de41e582d316de0b645af849d032e445a059c279019a02cc7a28574874f14842a441b7807a09e40668bd900be2d9c36c80550e6206da198cb69031a436a0dbc00d04f23c1c5ec8b69212a2d9a059c3cb17b20e9a04cc3ab036e2dac5be844716da02cc1988b67044609d406684e50a9a158c5b984c916f20264273d14d0d89026604c8b7b0052172a264cb7d0a9a0eac0db8b6b088e2db4059833116ce088c13a80cd0992249c03144e5875606dc5b58b7d088e2db4059833116ce088c0548b63019a184434c84e51d262de403186e10e8215841f28b7316e236ac5b78ddf16f602640c784e68ac30bd42d444e5877e13242d4867316f10cc605485650c220b641988b5e8757111c5be800d09ca06dc5b5827516fa15845b680b316c603342cb8b7907d219cc2d484f50a9a158c5bd8b730132063c1d586ab893e172e0998b5e8b2f2df40db8b6b0ac209d40598b63019a111c00684a30992018c370874116e200fc2cb8dab16de2f0405f85cb00e206245b045cb888e003405f9153005e34ea2cbc2990e2d1586223800d0ac115d61118b668167111c00680df0166158611184e596ce0c2614b85651f3502ce2818b7901be033422380b309ca2da436c87311c822d9c14b830889cb018c264c3d716e102ce06f8447001a01cc149906b1c32015c0598b5f16e6140c5bc849d00c638148498b75171a15345c74309801a01542b290951e7a18345b48b650b5a3c1a0dbcb7d088e2a3c070828d061206dc234836b96da3a0c2f48360836f15945b3854d077e2dc401f8b6d17b63a245b18b6f019635a414086d9036e354c85a8b6486130a342238a8f1d4e340c74185e31a350b965b783511b7503e624c916c802719dc0668b6b019e2ddc00681230fb22dcc0658b6316be004c24e8b7902762db2009cb5f0cee03345b580cf16ee003409187d916e60f3404a8091012603e45bd8e0f00aa2d9c11385530026463c1d240f996be19dc0668b6b019e2ddc00681230fb22dcc1e6809501222ea407c83a900aa154c5b34225a2d22d8a091c0cb16c637e45af80cd16d60a245b38227051a2dfc2a8828716d220b46a986d90e563454048811d0006165a07cc00d0182033c5bb8677019a2dac6c08b7f0fb202fc5b9844101ee0dd45ba402b8e62003414a812316d216cc07c8b730ad63ed45b28f0716d6087c01582170fb22dda091c7030bd60fd47a282e30aea455c5af40f98ed20ff207bc3cd1e0903960c78f38813310ec5b983e5024101660708d80805f002c0158019005a01d433b8b7516fa10d45b9856307ca3eea014c11b0611002e07c8b7309922d84005843b086a452c5bd400b89922d8407b8b5f013203940118029001a002c5bd822500b20dac5bf86dd08a602fc0178b771e3238745b186c716d500be017812316c500be07c8b7305ca2d9c1e4802900460dac5bf800b16f63cac5b584e51736153407b8b5f0132089402c802f0dba37c40cb8ddf16dd13961b58b7f05ca2d9c0058b7b004600a40918b631e5637ea091c05906d62dfc36e800b16f600bc11280f716be0264072818b02450dae0058b7b00b200bc11284c916c203e45b980f716be008c1b58b6b1c3a2ddc27287d316c5139602c800b16f60dac5b5822501ee2d7c1728b67005e026407c8b730aaa1dd21b5c0f916e60b945b3855500162dec02c802f044a03dc5af80990046) (ReplayFast.packedGroup 6 0xae21a806d00062ddc02a8013019a01245be809916fe09e40158d731bb6153401e8f3d16c900ae0cd8b6f005642fa024c013001a19dc05f844716fe153c13c8f1d19d1000e02a8013053600340248b7d0cee08bc1ee80bf00a21b745b983c716fe114c2268b7b16ea39748b0849f069e424c001877b0dc6085a028cb7d07ba004c117805116e60ec449840518a9a0f7400980cd078e2dfc2268b751bc21dec37190cc8093004c547804916e610bc028854d0aca15a42af8b7f04f2028407b822916ca2db479f82d305b217dc5b782cf16be1a6c31f819716f61ff42638b7481ef45cc10b40a18db21dc48ae405180922dcc009829b001a3cf45b2803d0452085c3708741226a087c0d68f9a809315ac024401396d6004c5be80a101ee2ddc0288b67051215ac2e5405181ee2ddc5b580a100ae00341268051086610b45bf8b75051a01d405f405184ae08ec5b4827b00d603dc5bb80cf16d601442bc425796da2dac7338d08849b08ec5b481e104f62db407b8b77019e2dac050842b089e11242288b7b16ea2dfc126904703322d7a126c06b1b161ce4409423b847608842f9423b81ee2ddc0678b6b0142015c028800d16da08ec6fa8bef0856113c224845116ca2dec5ba8b7f03b601b47e282831a82095c6e5423b96da03dc5bb80cf16d6028402b805100262df40068b6900d609ec41687291a82093411d80bf0856113c6c58b7b04af411c7d48b5e84772da403a882104762dd2126cb6900d6033c146828b16fe2dbc6848e3a847715742b185d516fe16cc4114225807e048a07bcb6b001a004c5be80a1088603dc5b380571bea2da40f083e501322dfc0288b890e4e35c4409914081ef0a242b58f9a814301440098a8f16e60b6c07b809916fe08ec05084690e860dac206843d050e2da4112841b16ea2dc42d983c507f237dc1d240a196e20dc45b8803f077e10f41d2877b0dc6028211dc2e316e62dc41e28b73002603dc5b8837101322dfc21e8051074a08ec6b5860f049a0aac5b78b63050e032c198424d81ee2a3c1108b6504b6095c680423b887a34ac84281e1231503de16d8b7300a200345bb823b16ea0b945b480731bea37bc5b3824d00a62d7c07b87fd050209a207bc18b032e03da172cb7300a22ddc11d8b751bc21de46a082e517122d9a172cb7300a22ddc11d8b751bc21dcc3c082db00262df4006830907fa2dfa171cd9516cd08ee5b98b77085e033c16d800d00ea37bc5b3823b049a2da41558e0b16da0a2c5bf8b6f1a12436c3948be0849b00347e98df484770b6c00680751bde2d9c5b9842f019e014411d8b7f051a02fc012824d16d217246ee824b0d320cec3f98b6e849b10bc0678b6d06b22dbc68490db0e522e2211dc42f0792033c0288283047608845b28b6d06be0d645b18b6f031a09345b48da721b635ac1e842db817a387a134d16b16dd08ee067914e844b2a3c1b08b6c842f0f248b3412387a6376207bc35b16dd014607b8b670a9a004c5be80511c162dfc2aa8b7302463bcc10b8b771d422f9a10bc0511842004c5be80511c162dfc07b8b670aaa2dcc2a681231de62dd45b48b71035716cc22a8439007e0f4c5e88fbd0a621692091c0f716ce004c5be80511c162dfc14183e516ee2dc4091800d00ae37d45b4854d21622ddc21980cf16ea2f441b985b307f21c543c14123889e11245bd8b7500da081a050cd690449014607b8b670a9a004c00682a703562ddc050812316e6015c0288b6900d609ec1038b7b089e3dec05f420796e23c743af405180ae002c006824d1bea01441d682171a1d048e05083bf002603dc5b382a703562ddc067854d16fa1554217823b16fe2dec091900f040e2da45c6824d16ea2d94110803d00be1b643b89093093213145bc420796f6033c035827b03c245ac5b786b7033618246c585ad1bd9048e5bb842f07360efc067853102462d941268b7107da2da41b8806b22d62dbc79a8d6b16da1aac1d140a1802603dc5b382a703562ddc2a68b7d0b52169429880a116e615541e4823b16fe048c5b2824d22d61adc6818609089a393a091c22103b600f48b382070e461b82050c0130a9a03dc5b381ab16ee00347798123089e02842288b7e81432dec5ba842d00da033c1a8828322d62dbc34d819b0141048e02b8123017d06ae2a68b7d001a02645bf855516e6110c3ec83e5024700b41db40f78a9a004c5be82891e823d1407b8b771d060c8c13685e70b4a403c1f48d2e81ef15340098b7d1e8a2da400680f716fe0a247cd812316e62f1c11d8b7a81ef0a247cd80b100aa1cb415583232236178c30440138cee004c2a686ff01ee2d9c3638f4105f62d9401e812316e6153c1e68b7f00be113422986d916ea2dec3b8909316da127c8b841238512172c0d540f7802619dc00685510aa62dfc5b9828d04d1004e5b680f7002602d46d9401380aa2d9c113805300262dbc14084c881ef19dc00686fb01ee089c37f8b6716da37bc16d82d905a610ac0098b7107b2048c7568b7282472dc45b78b7f089e112422183b116f61ad42118bd113e503de37d8b7f0cee003407b812316cd03de38b86fb16fe19dc0068def08560ecc5b986cd16ee110422291b116ea2dec1ba80f70eee36e403683cd051239746b980cb00262d8c17182e51b351b361e68b7103de00fc3bd86e322cd0ece00584490766)) (q (ReplayFast.packedGroup 6 0x2d8c0c58d488057004c5af80030182088c5b580e101ba2ddc5b1818b005500265b7802f16ce2dc401b80090002004c5af8197000603040248b6b01c22ddc1e98daf00b9012601b806916c201b45ba806b16d200240098b5f032e004c5af8d83151e1b647598b7d1e8a2db42af8667059e386a01bc01316be065c00180c10efe35d438d87050aea004c5af819700060304005800d16ee3c640708b6316d635541a98dd116c24614896402f80262d7c5b78197000603047ff822316d603845bb802b8666000c0708b7700262d7c060800901760472009d1770056004c5b98003005e02cc0e980e2805f00ac5b582750446004c5b9891d0006030489986c4805715c400180dd16c603845bb801316e62474060818d22be2d9c015854d0aaa2dfc5b8918120e62dd46bb8b8d1b8d00ae00180c10de9004e6a2891d000603040558a8f00262ddc78c80e116c605145b582d905aa0b741688b6716de402c1118275031a15340f2401396f2247400180c101562a3c1ed802b16fe004c5b580dd16c605142b082d505ba0b445b38b6f20160a040c6854d0ac6064c5be402b8056004c5b5402b96f20f6c0058003018202ac05280a3151e03740a282dd05a24634805837b0db2076401a803700b9004e22a8003053637e40714003805e2ddc0158b730026000c5b382750446012436c8d5304220854002854d21622dd40918b70809300bc5bb801300062d9c1118b71007e0f4c8b3402f805e00ac5b980570026000c5b38275019a00342218049013219dc05f829316d201ac07c80511ae903e6024802b16e6015c221800d013219dc05f82990241012607c802b16e606ac0248b7516fe00ac5b98443001a015c07c814b02423c545b485b300062d9c0178013044620b4393878108d210341fd414b80922dd4036814b00562dcc07c81ab8a9a434a0a5c02f0026000c5b3827504460334365412196de066c0c68b7b09fa2d8a07cc04916ea01b45bf802b16e6110c017801300062d9c13a8223019a00341df83e509ca1c445be873f0f9215443e682a50bee0cb45b7404980562dcc858800300262dfc0248b6f005e2d9c13a8223019a153407c83bf1d1a450c38840f980564562024c02b16e60ddc221802f0026000c5b38223001a1f348178b7c805f00ac5b980570026000c5b3827504460334006842b123a13245b78f1516d201245bb802f01f22dfc21c8b7116ea00fc779805b07ca1b645be8d530aa220b2024c04916f6004c0018b6704ea0334111891d09922dbc0158b7300ae10cc2168b7f16ea01d468540f9801a00ac5b98057005e2dfc21c8b750856004c0018b6704ea0334111891d09922dbc78a8b690a9a20b46868d530db2052a017c04916f6004c0018b6704ea0334111891d09922dbc0158b7300ae00bc68540498026000c5b38275019a088c48e84c916de00ac5b98057001a10c421f843716ee2dfc5ba82991ac100ae015809d123a0122015c00316ce00ac5bb80b30026088c13a80cd09cd02ce2aa855301322dfa024c02b16ee004c0018b6704ea088c0668b5f009215340598b7f01321c2421d8b7b09fa00a2059c01300062d9c5af802b16ee09d411180cd17b210f438783cb093e2de427a8b7a8093004c0018b6704ea088c066804916fe155421e888d0d9501260158b770026000c5b382750446033404c8553079a33a45ba8b8d16d245ec416402b8736004c0018b6704ea088c066800d22a203e41e4842f16fe1b142a6802b16d201cc14980bf00a62d7c02488071b8501260cb8b6f033217e2015c00316ce07841e4801300062d9c13a8223019a45f2001c013019a000c1388297051e0a545bf8b6916de01ac0158b77086602cc5b983c901ee2d9479f80490a9a17dc2fa869b0b662dec5ba913b172a2dc2024c013019a000c138829716fe0a3c5b4802b16ee02cc5b983c716fa0124219806b16da35941d540b3809200ac5bb8003051e2da414b8b7f016615ac5b88ef303562dd2059c049002600ac5bb8b7d045e0f74498404980060a5c5bf801300562ddc1478b6900d60a545b7827101660efc21980cd22e60122059c013000609c41478b6900562ddc035822f16fa04840598b72824315ac103832f16f502ce5b68003051e2da414a8b6f00560e6c1f68121235500ae001829716fe004c01581ad045e2df45b683e507d22dcc5bc8b711b4a02ca0d6c271019a0efc5b8803f1fb6017a07bc03d0452017c37080a18e820a8a028cd77228d00ae009802b16fa08bc5b883d9126100ae0158dff16e500ae0158003052e2dfc1478b69052a2dbc009812116c62db409d80b28093458c6ed402b80060a5c5bf843d051e2da4035829516de09c400980cd0a9a2dc401f8371078a3aec2a6843d019a2db45b883c51b4a0e945bc8d6b026635d40cb8b5e8007015400980cd001a000c5bb8d6116ea01b40248b73005610d41ba822f045202645b28b6d16fe3cf416982d904f215345b78b5f032e35d46b5914d074901260018b7700aa003422180bf005a19dc5be856b07ca3a1a015c00316ee0154009800d00562dec2229095017e2da433b809916fe16cc02483bf036e2d9479e8f67104501268c3881c8057000c5bb801300560f341e5809916f22dfc024818f03322d8c0988b5e809309e421a806d019a35d46b580490fe24582024c279019a3b0c36c854d1d55) (ReplayFast.packedGroup 6 0x248e1db849091c3217426088e0923b19e444a48e180a6050c0e580229193015c02a85270bf630ca443c1930c723baa432c05700a6336c24f8bfc839b073481b482385723bba2fbc5ab0afd0a4614885f6904317945df481f8a4a079c2a2481d80e230b240dcb9d02ca30a22c9c593203e28242ca89528b27284c2c9895a8753066424f8ba90751205e18f8312902711cc24a480786e21fe621e8d6c8927172c24947f381a634123f8c6b920dd1f6631f87d388ee1f4a3eac1cb01c51f4e23a8034814717a405147cd9206176c46f445b8866116a283c6b91702142c1b385068f972a5c2a447c98056113476b46b3809a0832305c0a7015213ac30586b28f6f41b452647a98bc614bc12185ce823f351c08f4785863e09146f547838c92136c0848c7c8ef31134841477580e62f0a3afc49b1f551d6e21680d301ca34c2186c1a7061a221a383c0cd045e1c1a3acc52d0a5e172a3a1c18f03322f7239cc8c909b61364470472f932a129c4c5472d886631fa395c4e909a51c9e21e8eac80b700ec065805a8e4701ac1398d7486bf0d7c5464717848a423238ac66509d62e02388c4910c723cea36bc1470dad1c3e3228992845708ac16547098c862f3237fc61b1fa91bee32a858d0cd91be619586cc8def29542ed8a1e8deb08ac6d146dd8a3e026236bd08106ad1b361ab8d931b191b2e2ed897e8d8f27242ed89b28d8b00c400f81188d7726cc2ee89c28047005c01186ba8d6f1adc38f46bb8232050235bc7051f551ad60618e488d57031403e41f18c7607c234dc9bb05032314084896884fb0a0413e8c568ce7359c1b246139f3e133a307c15f208118161958c728bf323ec4cb8a4d1afa29ea2fbc6370c6218f40fa45f38cae280a2eac4bb1a1a0ed42278ee08b97044408b803487fb06241fe436781be0d9a1a7c659069d16960c49062842b00fc10a43a988760ea22cbc59121dd163e03590e68b0f0334866416989b605a22c2c2231e6d15e621a8ff48aeb103c8d245718d8237ca161c6c1058515a62bb91a08ac3030c85d455f807243622aec4c121f515662268ddc8aab12647e3451182be424200cc02d003110e6334843885a31ae416841ad82f206b227dc5d9140113ce60e85aa89cf191c3ea44e58c921b5a264c6571c95131626d8d28804309cc60040198032008221cc653125110ae2798e5888470aec77b4401809e34b21fec0c522210fee21b840f0e0240643fb43f9832e362a1e8c05300e2069467643c7834e3c521dbc635172d0ece0cd86f8875b17942308420854b1aec152424d864a09320fcc21b03f10eae3d985110a75026e36083251cca026a1d3c10120250e663218c2a86f717a476e436b8c9a3f821b3c44700210d9663784690a0d0d8624383e086bf2a042f68a8686b717942008426869f14642f685588677191432389f48667174c2e6833185261842175c06b1afd07c617582ed052a07c2197c4e1101d0a9615286b0865b190c6c843098bbe0e9a183c6490f4e1a243db874f221e14f217dc5110c2e3dc42e742e59ec63b9a171c18b03710b762378405100a125216dc521005217941d382531f090b4633184ef0c0a1ab2167c5850caa35e2152c6bb06ce0d9479586ae84af095c0fb893684d30dec1da41f783ee095c1c5892e84af206c0fb424f8d823e5a126c2f11dd908ee33186b0812b1dcc36d83a3012a017210bc22d0a6e01847f58398842b0f5c5f98d7b1ad1084e074810c84230604025817e840f1b4430e853a83cb1bdc309831283b3178c63b41b7809634da0d6c0d70357012c0474009801206ac2c7858b14e906ae2c38a7a834313b481e41938bc23fe20b8c52f0051052e2f18245063e09b2091c203055e35e2090c1211906088462a4121844e08b4622411d872213ea07cc61d19ed038e193817e8177185460640b380ea112c79440a388c210a204fc31d06cd026e36083251dd902662f38548812f177c738405181a21cea024c0eb1b6d00de253802f88da0e4426c84888057178c12285d28053101473940138bd22192008c2991e59003606883068017034c7404009902e2fa450940078c12184422685d2800b178475840038012002c5b391af000603845bb800b16ce00340098b5f000a027c04d80c1050a001c5bf805b0db200446c1400b80262d7c0148003018200ac5b2803d000a0a045b7827516d609ec5b4800d0016093c6e68b61030a3cca015c00504ea2dac13d9188801b00140068b6704ea09ec1108de6801b001400180a3001a456c5b791ad0b2d00a600180dd00132dac002827716de09d40154005800a00245b9809d00262d7c00180c1015600a45b3802f086610b45bf8b7506ee35241138e3f16f900be0098b5f00062ddc78c80e116c61f445b54029800600a45b2802f16ee3c640708b6316d608a4339402f80122dcc218843316f62dfc2bb832e8053000c054800916e6079c009821f0aee2dfc21990991e3204fa004c01316be000c217843b16ee3c640148b7a800b0024002802ba2b62d9a002c02b006e0014001801316be062c5b18f1903322dec0c88b61005600bc0b88b70805f000c0098b5f03162d8c0d08f18800b00bc5b5802b00262d7c00180c101561dfc6ba8d3b17a61b64394800500c6084c1df839f0a9a0eec5b9403780262d7c00180c1012e3522017c02b00262d7c00180c101ba))))) (q (q (q (ReplayFast.packedGroup 6 0x42ca614c51f0a87160c2a14c1d8b9612525f3c01b183a160c832864d0cee150c31c863317cd26f634089bc984335341354c1d8b06152a1b3c367027d13c6332834d09e21ac260cc4dd181d302e26c88da97db2fb401144d78fa6135a50cc4dd1431300625c81d50a1d2016237880497fb18e42674bf98c9e11bc31f4bf3869602fa176c341068602fa174c2e905da0d0473f4bef892211c42e58496925b099c359826a925724b4253892a97cf100424a4b9787ea3b82299c1af017d08ae334822b0b263bec2c8894d17e214cc456892f174e250a29ac2d10fe22e5a299c59103962f9c2c88643094e11b429a8bef178a1a1408087dd0a663f5c48d4bf18eaa40a25f7c66f197e3db43ee85370c4e3272299c747055e361c29987d697db38c47eb4535978a1f743cb853497d33d642298ba486af0bc41ab4be79f5a250a29acfdf0a6a14dc27241d383a60042115c6690b2608ac5318ba711f619a452684a709b617e25cbc4c10d722efc5008b96813f0cd404f492f89b6311a115c6690456433a283c6b90a0d08ae33b822b0fe219a449785928457298c334859317ca254c53e89e5132e072c08a8a4d094e2f143ee87e70e8e1d9c37a89c300463f5c194810104560d5237ac6f505c92f9617884c101352f86275906917020d34500492f8d7213044978bbf14012f761948022854b0cfc1524bdb8656339a5eac32905f52f4e507851516db31ec49849ff866e2db24fec27900a127d64ff89f48ce719cc4fe4bd182be3d325e7c4090b992f361938bc7811a06025e1c23105f517fe3608f74858713641cc409b83a23d7404d82c28bfb17f42ff80be978317f47d984491d612efe2788c3e972b13ac7ac49f3867e2e94178805906c50a9633282f10549217686b86ae8f631ec43b0900c806f00dc42e8977142628245ca831f13e643a44984b97a1f202fa5cacb95172d2ea61578c52972f2e5c01b45078a0e1ab25cbc6b908de125c85384eb18312e5625c803682cf3dbc0b38fa28fe30d2c3f8489b864e226a5c7ce2304cd2dfe5bd81c3017e036c0c24b7d834e3f9a409c6570659005e00b88128eeb005c3ba481d802e20723ecc0170fb11f4e00b87d28a0f005c2834493802e124a3acc0170eb1100600b84008b97005c2e54367802e0d9a1e3c017078d026e00b809a854b005c15240b3802e02ca5bdc0171f3914a600b852896f3005c6b04059802e0162008c01700212dde00b90fe96eb005c7f84b73802e40d25b8c0171f852dbe00b8ee296db005c7f64b6b802e41c25b4c0171e550cde00b833696cf005c79242bf802e0afa5b2c0171f112d8e00b8df496c3005c78a4b5f802e3c7a547c01717c929a600b8ec08387005c0e14a0b802e3832502c0171a1502fe00b80be9403005c6764035802e00d2239c01708e527c618f89f093f7216476b49f3932627c61228f90932b1ae42758cd493271764507493789d63baa497c0170d72408248ec4eb214e40ac26948e19dbe1c5a01bc0370cbf197c261883c91933a542694037806e284a19dc017011a3bfc7fb90771abe060a01bc4eb1eb213ac4fc8a09067600da44ac35504620a6c7c1433b9192005c3aa86b9139e218406e86650e2e2e041948299069a3c9483481b11f46002416886e91f3a283c46985d91da500de4fc8a09067603744f78a13112a13643688799006e280a464c4a71405226e2f4808d04d922562ee8a08911f0914666802a81bb19f406e8a148f3b1e7418790a88f3b178420280290ba2149c6ef46fb9dd62f5c31c888a8ce7129c50240dd8df60374251867281bb213c4fc879d202a0372445c4050052430c269479d8d0a188430f88d312ee04243ce488393f627c4505487b802e1f4c85080348ce71ae4275883d0c6a3bac33945c589d618e431984cf0b8a1c5a432c4bd1de9217632f84b71079216600b8dbc909f11bc25c8490907b005c2758f5f0a0e1c5a412c1d320d11c5e2758f0c8df719fc50746e98bf63e521abc33f0dd1070627586b90a1506ee2f1869681bb1a044d640b7802e2f5477482410fa502d62f28428814b005c037912308e6124202bc0dd1841015610d901c802f005c42e40538bc6173a00bc01705e22382013c1c1012206ea012c64f1ab5008e1908cb2802f209401280170046009c106888305ea02d405280550556168c43f40279106217442c80b7016a009c33284c10c222474412883d1116226c43d858d00a617b4447908d0462327c38b884e80a7015c029880110ca126424d8bf8804f008c17a88951106222c42c882510ba015402986fb0fba1f9c3a38767107a009c0fd82c505960ab408082ef065223241ab402790ba2094013883d0df61f9c3b387dd0e8e130404c885900aa014c31d82ef06520d5c0d8813f020208a4165402790b2009c41e88250df61f743a386550b060154029892f0daa0b1419481fb05de179c31d8548804f21744418027098238923eac1550fa923260d884c1027d220e42e8667110616747e848838046220c33382f500ae01544128895107a24dc60588c90a4e33ac44d4883904a21741948dc90b3a015402990f30572008c17a8883112a20f442789370b2e302c464889a926f220c8748894925f015402982ad0c3629a2494c327011a17a4137492381220172470c05500a6130449188e08047014c42e84c10286072c011805500a6) (q (ReplayFast.packedGroup 6 0xd2c5c047b18f62401a301c3751e3615e2300c6030c0202fa64bcc9712a532de500850e9947177450f4c978bba24e2412cf5f19d620942fd8cec99172d9c2124a31950e176453d48839462220a5c1cb83147528ae515804b02952f3e22688c88e7f1cfc0398859179e00d2644ca6f094e2962530cc9719cd195632b865514c12fde7ad8bf69907334c21049e193b6129c4f04937936613644dd488b89d6171449b888b1905014621f805097ef21645fc488789c217ac4434bb38a0a13d420d84ce8b7f14bc2df4bb196de15222dfc8590b7e01cc39f4bad88ea102426a4a4f94ba322452a4611949e29ea2e3c0a9015618422dfc60910b2171c2df80af1759293e2ee8a3a94632ec4527838b071e28c25d8c38d071e28825d6c52d0e7e343c3084b85889617425c1c39114b529b634089c494232e141e28b83000628440b08bac94232ec41e28bb293ef17644a9455388a2328a2a8cc8b141d153e2a785510aa632da2a7cc610a9e31b22e7cc6107923192003c0070b9d1cfe2e785d100ea2162252c9f714da295c2528a108e53159c13442a1819a09d4150873f1aee1ca45fb4d1185c204f2685c0cb037d342632d8c709917322c50a4d05851a183267bc5190bda3a3c24c85568e57055419090250e561f4c0e1821099db13c4332899509d61c5c464844d08162474018815a99d7199438b482589e20b443f88b67104a02fa294cf0b0a522dca4bcc03712f133a61148d3a8c1f417c3078d8898ef17741cc4117a0b22eec79d8111022e2dba103c66d0fba1f7c3d9820680df01cc0378f5286ff05541bf498397762544105801692eb145463b90068ed729442538a648b6b3b342da8ca704fe1daa4b9c973095612a44c1497392ea129c4b94ce7948a12a44fc4cdd81a238e266dc4d9147927d63ee8643117630f44bf46cb8d9627d2669d0b107d932962758ca4999319fc3218cc8999b179480290de9967179481f4caf9252015c44d4c9d87d216aa641c635170131fe118889a98ef07ec28b4c7386e23c425dfc2411f992dc60618b7096f73d7c5bd445b8d722efa05bcf77016d073619181cc81ab035422d4c6f8186431a07cc61501f106f606981bc93cf18dc4f34c018d823002447c31f111d13c635c84f08617148c784429186160a422c8c649195d081e3228206842f00f410b41238b22048a396c2790e592dde0378b7696e3011473c41f7881a07da07cc68301f1252e068917e8017063c00543dd87ba252a280c68d0a010c6e18d8b709457178c5154bd9819a3712141c28317b106f60c781bc9737088c5cd41ed8d0207b2422c5e310892dd618d8b748a2f226c8119076870b0e1428b853a98b7334c1e28cdc93cf18f44f390a696bf190c28a8cf508fa18a2339c673095212ac52443498cfe406c2538a6e868f0d241a38b5e98ab01546064b7b89d60b4435c8ca50c0e2dea624c8911d9a2212623ca4d0b22250a2c6ca670b1a2532605c6c103aa384a41ec66310792e5e0808f8090e72e5c4398c0a916f311c45b84d91169311e26d84dd12f523ae62388eb09b22372623c4db09ba2872622c1091e9930fe456858d120130ce26e88fa98572934614c4a714c5308651485db14d52f9e0a280ed02851d963b28a1f09ba23b25f0c04f092d2f6e2398f6489af055c26b4a1982ae2864269863d189128660ab84d4914f229c50c4b9f99960fc250cca1911cd2e5e43988e893ff28cc26c8a5091b3236447884d911c5236626d84dd14451ee63dc84db09b2231a453c4db09b223621d9c43f07650c7618e89fe914b229c26d88a496d7308413346138c66184a541c9ef09ba234a53fc4e1172d279e275830d1701263e329869e925719342f28d5a8ecb136c26c88de8c3f187c24446cb895212ac52046138c7213ac30987168b170c9c1b5422b8cae19544c7421f9e8a087a02ac0550cee08ac0fd86cb06520cfc1a58c2b0b163f744958665107a2f842518764938f1a6c165485d92861634529481f8cca20f2365c71500a9075e5b581d706460da22cac6cb1339152e32b89828a0f01340278184869b070c0c2422b80aa08ac40f858b0a960d3433b834b1402199426086770b06151c1f585231caa141a2a5c81f0b1608ac02a8583173e19942a5868d10ba1abc14b8594925724942c689e6905729fc2ed8a348deb25a44d18bdb12e1150e15c8f02896b179c68c421d8cfa19fc54440558b06150c02a858b096a3d942388e2480ab08ac2a180550b06025a02ac5e70cee160c7bc906517ce087402a8473183915166f184e1216d150e11585430b1a30ac5298a830cfa15142eb85e5146a21ac53345458ca616344cd858b045619dc2c18a67094e2f1485287e712021d9c5f281cb13ce1bd44e3832102aa2fb41088101021e2dbc75c85448a8724ac2c5822b0b0613042a185231c49150e11585430bae179441545438a8608aa415c957105524ae11585e712563de4115401180220bba495c22b125630a2616d0a51159255e4a184a71299229e49984dd114d229626c88a4905720ac487492b8bca175c7f2882b125612ac4a1482b927225744a184d91c5916562a3863b0c66148c8228e24843f087c14482668b17162c498858d1419162e2ca858b12ad207e7ab822a843b147c3338fa7076a087441540558a3e199c40f805508a23f3a614cc29045530ae115851f0b06) (ReplayFast.packedGroup 6 0x327c2cb8d8701a21cf2028c051132a014415c85dd01c613740a8821f13ea0f8402a823300aa241447f8d8d0cce1f741d58bf8856b199c2938bf8843f13741c6821e853f0acc2da421f974e234a0a8c1511149038e02a80bb043e038c2ee8399040e0e345d38978843f015445880550bba0e64874820707222512071c5dd00aa2392028c05101c633b2028c21f01c605344278050846723e467a40518bba015415a90e9053e137426c88eb11b223044088653193e0cac37c823320221fac36a818f00a10ad62ee87b9073226ac46789dd13d2253c3a5906c843f038c02a8ced109e22c2071c5dd043e43a415a80e3114a152e332890c81c70ad42ee821f21d2015410384d7072204047c08055122e1a0407142b5843e01542ee88a70efa07fc87485ad053e137426c82b50a9619d432046f38a4e2dca320c5dd21d2152c26e85e300aa02ec77a84a30ce21f743ed87b319ca14ec32086bb993e0cac5e1467589ba0e342378ef51f023d942518101198623422a5c4dd11410ad646c88c11022194c64f832b0df21b54139823720221fac0688d71087e063c379429f8bba43a402a84d702023e042ee8055040e0e441cc8944843f178c45385ad00aa22cc10f829f0d76054214fc0550b5a229c459821f0bba02ec1038391071a00dc5d389650d02152c196421f8bba19d4458821f09ba202445e846f1b1a0cac37c87dd0fce40443f587530ece138421f818f1b46134414f829d028e1bcc6688ef11ae20ad411b421f8d020e6410f48b38bc6229c02a891111661aee278802509d61aea488c5dd00aa19d448884dd101222f46c6832b0df21f9c80887eb0ece10fc0c789fd1b4524462ee80551221243630989e717f123965cb84d69167177445b820707222432458c5dd116e0e6447282068ceb22c433a896a914f053445385dd00aa43a4459896109ba1a04196865712dd229e453814d12261a0402a8d1b0bba2fa460648a7829a1ee42ee8055040e0e44490487b8bba1c261c882068c2b08c417f42078c86081c30b86151ea9188610c89968a57042426bc7090c2a1884629433b864e0cea0fcc52b03f10d367df834c814b012c05243b3850a0eca056c0ad09ad1e767bb887a8df71e7437d460b8d72182a10bc3d9042d03de06680f6901f03645bb46bb901e3e847c046958c1a435c22684531dbd164628a8590843317744bf414d972a05320e6c8c3136e26fc2538c12829b01540e6814d04320d2c874895c8697177451e41cd829a02ec53e414d8d7604546c687dd0f6619f410c814d0696073434a87b7114d1a564a185970406401c4dc434b817607345038337945e0e6426c8a4c839b1aec81680bb0cd20d2a0a6c6bb1eba0744360814d1fae055434a8113039a097c05b909f09d20cda3dbc4d90f6d27d65158f80914f24e42cb8203200e26c23dbc5dd1d511aee3608219064602ec0ea8a430d7615c4270901106521d7235dc6bb13ea29bc2cb89b28d7736343ee8747114e0e6435d87b711f529be64b898a94871b040ea882a93eb17744c5d0e9114a0e62472c3911315086610c89a290570bc404f46198c9e40b210fcc510659086605d86691df6087c30c8d8d0fba1ecc05d897f1056193c816899d1f160862415cd8d0fba1ecc472882b13392396334834b205917f62f182451dae44ac2fe80068c331864327902d133a27d46c6482b929e261a30cc8b718ee25fa1a5c2f117ca0c562d58b2a843f02ec4cb4219974e25da0a8d0fd116d05360aa8da119f21384318901106520c5205dc6dd0175043e26c84ab07161862071c755065902ee05d80e30612072c08741258d721ab4752850c821f33ac38a906906963a92071c0bb064e179c184836b1e96038c07f80990a4a18cc31d8639064e179c0a88b6f021e04940a68d3282a3021c66740ff8432087a071c1cb01fe02645b7811301c503fe19082b902a2043c0928cef01fd038e19080e3030a05440438b6e8177309441584a31dea02ea46bcb97185d20ae05d8ba711ae28f446b80bb0612015433887dd0f861f6c672882b146e28d434e8a7f1bc520ae46b8309105628dc28c85ed184213244f748d78612015433887dd0c86235c5448c3d1211235e21c83090cd2015433887e30f7a235c60784dd12062a0c47a8c711201235e2eb8cb890e726cc4bf860f11bd187e33e867f14dd1866321861f0fba19ac30a86188c3f1e5c30f459d8cfe29521a4c6810cfe26e205dcc2500aa190c21c866d0fba1f8c3ed87bd19ca02ec2ce83090dee23941a488eb10e633dc46c459d817610e402a866d0fba129c1848d310692136426d88d681770154184859d017523964728a17187a290a699c2ef209236a4133459d8d0e1672612c30919d90d2632187ad07320d2205dc76501763b14612867f133e406c609890483e318e40f84d318dee129c610459d8dee16542ce8cdb82121f321b5c6c106460daa5f4c4a31de9167637b859d0b292e9666d8a5c83f30aec0fc45ff864a0bc4704433f85e217fa0ebc6c1067e2e945f484f103ae1802488c399122134b62ed8a88982704242cecf8d182619aa25dc59d1da9124e25d84929a5719fc51c4333880a064c19984470841187e30f87ac84333d1410c8b8e8e7f020404385fd0e7d34a60e581849a3713744514d179d0613340094d0f93ee2562673cb6f0fb1334e27a8b671703))) (q (q (ReplayFast.packedGroup 6 0x2daa35dc6bb020236243a287470ea21d8c44a8e468d7702341938eff030606c436b46198c9a20822f9c6491e9d14ce2b282971e790b2608482c88a27111429942f780d639aa167c1af16c1037617b8679142625dc28989ad01ba07ec6c3874f0fce17cc33640dd8cf2037450a8037059e234c50980bb064e24aa289c0dd142a0b3c80a88d281bb0b3c46986791426037428989cf0cf2284c6c687dd0e8e18644bb81fb1b0e26b4167901711a5186628989cf12ee0b3c4698679142602ec30c89ad193604040e48efe8c3319e450980bb0bca1934289824f139d16de79d80ba8a270b3c46985b706520cac28945b7859e19e45098d8d0fce1d9c42f87eb20221b341aa8279087e063c66e4513804626b2167c2cf12ed0cee3448e8b06590bde33c805514250b3e33c8a1300aa213c4fc84db059d07ce0f98d8885e707ec66642cf94c2304a04dc2f70986026a04fc6610d7e0bcc04f8d2e839b02f468240dd806e285450489770ca6015433687dd01ba283428982cf0b6e27ba06ec03700aa2854329866d0fba25dc430833b0a4e03744f7808d124207ec42a8ffd135a04043a587c90f0a2a3c77f40dd941200dc50a85e300aa194c33687db19ca1f742db80dd135a07343a540dd9412037401b87b713f2178c50a86bb0c32273a2dbc5dd16d90cee01b8a150ca628244bb899317a50b3e5048037142a1f0c2a68513059e264c2a88a0f122216dc0fd8c7e859f282401b8a1512ee015449081fb10aa0b3c7fe89ad055a04047688341067524860468037142a194c5048977029626b40918930923f1e5c3a38bff0467136c119491783f60532489c7dd03f63d82488c05518451fc616884f10fe202fa486c5db1bc524161058209006923fe03684351ae9086e211821b177d23e602a8653065918562ec8645198a1e9c0fd87c10a2d0cce2f083328a97189430a82fa884b0c842f084050a962f5c50c862f0c7233fc21248f39a1a434c21048c18c9a2302472c64918f906a60d4842c91b7158c793442d885a103c3fb48d18e061dc424f843b1add233e01f805d2202032c60d40bd817a3792463c37d19c123062f28696917f318421d8c68917b01543f548b98a4a22c47b241f9848207e202bc26d00ae09ba45ac08d06b50c4e7a29043062522ce2f3820b197114962f3852504121522458c639148e11ca453c61313ce1f62452c4b908e61242447c4db1889221e7b285a890e7394485883b906f2133a410c5df1a312026290800686170c2c2928f088f73086c3e9430b8616172c410454191fa26640848a50868b0c7c1a242c9859215022c4c95f0b122a123d7c89b12520a1c7418ff68a13080c6624083815217844458083080a322a201c40320ed004e0e5808d002614242658180813f0ae419a8935013d022619281c901111e7633e89bc8e970ae4768473d9a1a109a0e3ca3f0722297a093c127038e050a37dcfcd09211b5612186008d5b13c43328cd2871b0e3c1c689d08ceb39bc61b80be8b9b1d1c3a98300884b178421285cd1ce6020c3ba4641811a178444d8929047e3a0c2144601a0661e722fdc58107ce15f22fcc1e91d7d022608980888a971014812414f880a053c26943a7806631e2180cd89074e0c0229cc8bb09b6261a273c7af110e1fea1d5c1fb07550d860458f84843f1014015888f0c721bea0c9c1931dd617ac7fd41cd848a2f52028c0bb00a228bc071c0bb00a230cc05d805100aa038c1cc821f09ce195c19686810a72135c497810106c2199402a80510176265448681cc86c30e641b08f2f092d14e64cc899512cd139e02a898d09ae04040848f811481087e02a839911e623f432b832d0d02265446140e381c6087c05d8a0681c702ec02884e71386015402880bb0a72152c4cc8a65055e195c07144e78ca6015433684e700a202ec29c85f90bf616d431045fb817601444e145f98fb633943ee87531172230c197d05f0d42051c19745b58fba1f9c3a387530ece183a29cc0bb00a21a1c277c669185617e20e6c1cd12cd139e0a680bb00a22792203c67d14d90d861cc8a510a5626620b3c3f50b69054627886650c021ab47d784ef17e5038e5cb8c5280a3213c071815100a233b446c405182a2038c028805502ce0d8467688e286c30d8487484d7021224ca1b0c5d9143a24bc513416792f6267433f85d909cd0546071805100aa0544343898b116d05466c687dd0f2e1d1c1cc85d9133a287411988dc81c7014402a814d01c622dc3dc85e3043e054446c836109b626bc38a881f0652128c0b343618d0e015445f88d519d6207c2fd84a311b60d847b741519b1a1f9c3b387dd0ea61d1c0a884db0c1e26ba0a8cd8d0fb6339432986850c8622fc46a82af19361aec23f862881c7014405d80e302a2087e15c814b1da2031c40787c909d2081e2038bfc82a301540a88207043e14e426b8109135e1a041968657142d14e64bd89630d02139e273897c843f22fc45a88d50d02135c2428c0c82a3015446f8621143e26cc51e875502122ea2071c5ad00a201540a686531b1a1f9c3b380e30572054410f83ab9da234d4063423382120b2c29c8c10843f27444b68109221a247a0a8c14d118e3b44063832905361b52071c0551b1a1f9c3b387dd0ea61d1c028814d01c621cc4e8896d1942269a071cd8d0fce1d9c3ee8747118e22fc45a8da32082) (ReplayFast.packedGroup 6 0xa4e20886d8847301842b088631ee609645c540638fea00060c780d30f221e4c0008d770e42158403190cb1a162e2c14e8c4104b23162112cd7722010796005840d082a06ac5c541bd87a603720b0c5510c1231b207dc49b1c6e31a206cd1010dc61e5421680d881d710c423d40d99a1a318a06bd101081e0dcc7ec86da81931e8425740c1879602ae8848560814f1274501407d8526315a03cc13117bd0036219843118da2da4634400b801a002c31e84d100fa057403c8c65001a31a4218800b014e03ec186815b18ba0c440cd8c5701562e2c06c80d718b230542c783530e42342a055c00b00fa05741868c5d01f6029c0ad831118ae0034634819b00f2319421880c103ca436a03ec07d1716156c3f7407d80f231940068c690862002c2ad80d901ae316460a807d05c231741a981bd0e363a7c11c407d80f2035c60a855b01822f7c171871f1aee233c62f400d8016156c03c8c65015630541be8c5f119e00fc36c86db0e1a1b9c0b08c05001a032483f80eb1715003603e8b8b015630540b08c0502be2ed400580f118be00342ad8079119e1b643b4841918ca1c0463183772246175477a416198be156c03c80ab119e1b643b4822518c901f662f855b00f202ac46786d90ed23054632816100f903ae06c8c5906a63174170814901d62f7a20cc15d18be01e46328be301022e2a1bec18d031631741708bde86c7169460240ab98be029c05480ab14d22e2c03c8c65082a0d8a112c4cb00fb1c04631400b98be089403e8b8b01ae01e463280d918b2002c2ad800d119e1b8c3ca80d5085a31b463183771a1a39542b183f286c7156c6d6422586c62e2c1128c6106fa01e4632842f08310df61b1837d17150d8e112800b001a317a11cc32906a6252c1b18856801b31842ad80c1007e157c02e86d90dc635dc3ca807918ca035c60a80d918b210bc2ad80c115de447463184cb180a01a40c4894b001a1c8c62e8c6d0472315a2afc0790ab611661f780dc844b002c2ad807918ca02ac5778c5f0abe31ac22c8b8b01b2218c62c8eb30dc208943df8c6321621534263c0550b31116657780ab0016317c2ad807918ca030420a845918b215d46e08c6d098e402c3528d02898f317c03c8c65082a002c2ad80c115de15b426390a318c515d60f2879088b3002c62f807918ca105457780ab0abe0a6c4318459044a10cc6318c6d2162131c2b6455f87ce1ca472844598ab601e463280c11c9a157a20cc55b018211643e344118ed20fda005cc69001610645c5437d80f21ad463241e58ab635dc2b0400b80163184634855b00f2319406c80d718b230540f28c6300da0df463682790fe50df6631837501ae305406c8c5900f23194634855b0bd6317c218803f085a103c60387910f1e1d6c11782290ede1e0413983970f6215d20f2c0d918b201e463284310ab6459406b8c1500f231942ad80c10f2235ac00080d918b201e463280ab15de09dc13c827318ba31b462b85c9010a102c019836f06fa095439b87cf0d4e15340f2400b98d2002c2088c6306ee16145c580d918b209e41398c6d18ae02143bc458598d2106603c8c650862156c06084190ab61582208c07918ca10c4208878f0f0201e4632870118bd157e2c2855e8823156c03c8c650182115c2088b8b01b2459462c400b80f23194634843100fa2e2c06c80d718b21b3460a807918ca156c06080018f221e346bb800b00020172366c55b00f24594632407d8072156c03c8c650182158436d86e700fa1ad620a8c5e8ab701e463283d318bd08e62e48291098e156c7d840798182036c5c5803900f201747bf86cd18da038462c80db171601e435a85850072030402e83bf11b501e63668c6d00f23dfc1df8c5f11b60f6463540798daa319c36d86e70db21dc406d8b8b0072037c60a80c10dae08e46308c5f0aaa31a403c816182c2118e2658c0484731b5468683770db61b9c36c87310d9a31b406f8c1501b62e2c0708c59014e0f942318b9f0ef216b462b827318de05740b08239180a0be45f3815a8daf1b6c37380db1716038462c8c631d5e317a36ac0df182a036c5c586d7176a1b541f180dc8daf1b6c37380408dab318436c84f518d21b4e468812d17bd1b363668c670da613d463446d381be30540c780db171610fc0708c5904f21b346338c5f17ea35dc7598c6b07d215847bf8d0d0da6318a366cc5f01c2316413c80db171600e403380df182a03041eb8d690db21b34634843f031e1dfa366c0c101b62e2c06f8c1518be00e41eb8d690db61b9c3668c0502c201e2366c6db0dce317c06d8b8b0072030403e84130996318a34ecaad0d2d060e0c182311961180e0aa88228b9b1eec37684831871151602a9010880706c42e6435b8a7a07ec3d741f58412082c67341cd8bc60c9c1378e11010e1b520e4c6870a8a1a72090c121039a21fa0a9c06d0c05026661889a08113054c77f8327178e03bc038808d0392054c77f8327178e03bc038808d06b624a4143832702a62f1c77f80ef0132100c044864d02aa345c0fa40998c6602640a98eff064e2f1c0778071011a0d6a0e4c35b1135054e0449059116a32bc046832702a62412044c1c9011a02243668eff064e2f1c077835b86b62412126c6c10499022636683270bce072477f8bc701de02245d846cd80ea41da201c3091772100c48246bfa0a2)) (q (ReplayFast.packedGroup 6 0x1ec5c583f500162bbc220841d099631a400d815d011e036400f80cd0196102c62c8c150bc60974680401b899631a4633801b033a305410a8c5e8037011424b800b00f62e2c20e844118ce2ed4061808f1a9a006c00f8c5f00a2056c205848511de0c7c2f18ca8818701ec5c584cb18d20fd40b78c150196036203dcc67008a2ed406180eb180a058c03d40eb87ea03ac12340ed89fa31a2075c0c301b1025e6338045176a446424b8d0d07ca317c6358097090a033462c82591882310c29b893e81b3319c6318045176a00ec06c80eb18c903960228bb5033e06941b18c1481b3319c06c846118be0f5c06e40d998ce01145da803b18be125c1eb848500ba1b6436f87710f4615542598c6119960ddc8178c6b012e311a053d10900b902966328be318bd02762818c6680fb01f46308441008a2ed400580cb013a1b6436f8721014a05740b28b8b011e007c2658f7f081631a44688bdf034a3a8c5bc8245063e3ada052c4f50372063c634409d819601145da803b0882002c02e83bf08d101f60228bb50076032c03e871f1aee3dfc02e407d819601145da8c050312057c0dc407b8426317a038c045176a03a462f85551fe638d2025cc5f18ca319c1e7800b2202036437183f30f2a10b4631807506ee11248588e190ac631b421980d50fee3164206828721e2102a024c145008b01140388c5f00922f7c076804b18ca079477a817900f9012e0538c6118be01c45778443009601ec24886350c7a11c4134902f077e00fc11c407b80922f7c0768c5f00e2319c1eb817c8097029c630844300960ed40538c6100e201141bc84910d89012e36d876d014e318462f8071008a002c1df846107ca06ac635867b007e2e2c025836f06ee0ebc63184131a3e0e5a025c0a718c20f94635867700e219ec230804917be03b462f804515de012c31e86370c7610046208f730a8e014429b89548097029c630800b008a11840d58b8b01860f9463586770dbe1c8436c844300922f7c0948c1507fa301475183d104e201ec634804b01ca1334631407b9caa199c174404b80922f7c1e880451d4601c40538c6107ca04a4230850b099e1a3c04e8b9e8093029c6308c5f00e2319c022800b15de012c01880f101e603bc602807b007e012463280a504721b6436f87030e423eac3af80fb18d2118427e81ab182a0ff45c540a588860f9468940498096029c6308c5f15de0124219857318d901ee07980f10062029c6308c5f00e2319c57783bf079e0f5403d404b98be01c463383d70236012c03881428097317c038804500162bbc0258c6909fe068c27e8c6503ca05e40248b8b086631b41318775224e1bec052404b809630140388c6709361d7c3858d150f4a1b7c256847902fb01142b0807da2462e2a025cc5f00e2319c0be8c69093606640de804b18ca10c4024404b808a3a640388ef505f2029c630800b0886207408c82710096013c5c58c4100ce158406186d909c61cc421f8f0f00fa31b20dec0710236050a0bec11b00e2132c631814318be13f40b6c1a918c9058601f8d68814f029c0388ef4814f01140538b8b02c20b845ef4161837a01c46338c5f07860e6c24e8a0308c20fb2053c1bd00e2319c62f83c302fa319423080a7037a05f4632846100ee01c46338c5f078605b46318427018610d42f285e11d5a00dc2a68160837b01c46338c5f0786011400581ab171606f463184130ac21b643b48578837b002c02281ab171605f4632839b00e2319c0b68bdf093a06f445f84fd182a118c35b83fc82db01c46338c5f0786158436c87710aaa31a4265816c837b01140388c6718be0f0c24e8e5f0eee34543d18fab0962301402880ef152d029e0538bde82f301c463383db1b5901ee6328c6b0886344a038cc5f00f62e2c01c81bd18ca140c27a8c1518d201c4631843706e6104c0bc87870dde1aaa0bcc3f718c501c60bc8070837b13040de407b8016011457781ab0bd201ec620803d044a319428184f5083a141460a8c6918c6097412a80cb031e10dc0368c5918ae09cc674422588aa002c02281ab00e2358c0bcc4c11a1901ee0058045035617a4577826100f614146348c65086205e2038cc6100e231940bec42f02f3012462f407b89ee098a038cc5f0a06305427a8c69019631841e2803f00ba1b4c36c4049808a07948808dd50fed011662f804918ca01145c58179182a05cc602818902ba034c0dc82250e3d012662f8045171605e460a8173180a06240be815d00162bbc01f80cb03721c7c6bb805d077e0f5c7bf8c67088611a420f8504808b317c061804918ce01c45ef804502ba002c5f18c650a063054171871f0e3a35dc37385611b7e01ec7bf8c6b081a110c3f04071861a01260248bdf00e205b660283d70ac21b7c39083fd02523052038c15d02da30540388c6107860df42098c63042a091e2658c68813b091c75b407182da3054038804502ba002c207807b0dca1bac3b48721037202740c7818d18d2317422784cb078e28146318f7d2345103e209841118c501262518049093631a4022815d081e01ec375872105c6072c60a440f8236105463284fd02850126022815d081e1bac03d841318c610446028191009110460ae84cb02da31a410a8c14881f057468a87211f560b8c602816d18290df602283118ac2030c73b430d825a319a170c0ed2245) (ReplayFast.packedGroup 6 0x34644b8807b13461bd430286f9065617bc2f885af036a06cc1818bd109c501ee38a807b1db1024e4ce867f18a9020e044802f909e261c4cb8991094e2f143ee87b30f2e1f0c017897f00aa0254041899d181225d2041c095012625c44cb8991109e261c2538bc50fba1e5c017897f00aa21042128969012e268c35c84f10106054204bc32b09cd02564cb8991109e261c2538bc50fba1e5c29c8c4b01ba00bc4bf84610982207c69289a31812267c47c4093932e26444278987094e2f143ee8797005e25fc02a86570d822e544d1809312ee312c1c786870a720f84048899b0a4e178467d8192812726444278987094e265c5e287dd0f2e00bc605897e8123267402a8cf480fb0e7c82e407b8d7221040d881c109d61ab4286407986463da4152407198160c5468c4063864e02340c1889a80b70e8428d855680970334783803d1ba501262d78047865622f2022c055102500b626c87088043070c00dc4eb170100365de8ce3173a321c646881b0041002e228844707d50016054828d0f15000662f800d18ce006c1df8045176a00ec023800118c6121406b8c6507ca001436d8238800b01145da800d18ce12140008c6306e6011c00d803b077e035c63283e518d6085c6208005182a002c3b68d43072a10342098b8b1a9a05740b780631c69003600d83bf008e000463183e318ca003462f401b800a305400d8c65009200b407640498036319462f8005182a0f5c04e402d803631940248045176a001460a8aef005a40ec2b080cd1716355c62c402d8002318c21b802d18be0dcc149402d80363194023800b0059012662f80470002318c221816c808f001460a804718c201241e5813118cd01260228bb500b6012c024800118c631840028c1515de02ac8498b8b0ef61b8c81d80cd18b2097c0bd405b8b9e3194067800118c6012463090930ef61b8c022903b1769012e0248005182a011c0008c6318c20dd40228bb5001604c401d8c6701820f2c5c59093012a1ddc3b68c5f0f46423c242840d095e3534071404998c20124633849918d2001460a84fd00363192024c005182a04c4023c045176a2f7c073800118c6318421a8005182a317c7bf804b008e31a424e84f918cd003688080cf0019011e0238e5f0eee1dec68a86e31246412a00dc00118c606a462f400598be0004631801b000a0fec63240058036063c0008c63008a2ed462f8047000a012402d83bf07c63184065805d1aee23fa02dc0cb000a01145da8c5f008e0004631801b086e063c270806d1aea35dc02e84cf1efe11d472140498002318c0368c5f003610dc0c780050092319a016c4431bf90016016809304e201145da8c5f008e0004631801b086e016c00283bf00ba1b640388c611d5a12644688c6717be0fa403c80e518d6316433b80590a9d01c61df8045176a002c1f1844307ca319c63590970cee2f7c07280be800b317c000800b15de03741ec8f7f18d6110c1dd85630fc2159c636800504d20a1413f8c5d0522315a016c093008a2ed462f80470002318c0388bdf00f600b46308f7f014d00b6138800b0886390c1dd8a03005a0f6473f8c6b18ba158c1428c6c80f701145da8c5f008e0004631801b086e0efc02e86d90dbe1dc43d18e5f18c20f8c7898c6680f3002c13b827304f2317462b8c6d00e634f2038c045176a41d402dcd150dbe1c1438f809304e201145da801b031e016c0df8351053a3a0c62c404987ae032c38981608037006c0d8804880c703a4602401b98d2317c0008c6309ea05b2006c6e30f2a4472000c045176a006c0068c1500022e2c0b280a5201200045c5800d182a01145da8165014a317c023801b00fa10347bf83108003018c20e8c65001a30540388c690862034c2068079000101c60388c61001a30540228bb51a1a132c1df836280e3003460a8063083a31942068c5f012230140348189012e01ec0388075001609c405f81af18ba09f413b825118b1025e1e0842f0de10246265807b80c610746328c5f078210bc0068c1501a6103463480018002115a038c3ff00c701c46328c5f00c6003460a8045176a440436c870d099614446024063801a30540388c6518be31a41e9806280f3317c1df83c11a1a3182038c00d182a006c804807c801b006c2818c5f003601d40058c65019e01c403c8c61089234341f38c6b02622f7c00680bf030e3d0a006c0750036319403c8c61089242c468683e718d604c45ef854d18be440437087bf1aee0f4c067800d10c6131a006c0b9001600341458b6318ba46a462b4079803601e4217801b00e2317c88086d90e0635dc067800b070631a426580b3180a09c403481911ae901c60228bb501ce01e2025c383093e1c2c3bd8e5e8037012c634801b180a01ec5c58c6707ea036406180cd18ca316420e809704b231841e5809102ba01c2048c499008a2ed40288c5f090a03242aa404b808a2ed400d8c0501d201ec5c58c670122103420e8c6518be440406786db021a1db40af908f182a31840258140812301145da8c5f008e006c60280e900d201ec5c58c670016024400f804d1db631042d683d70b4a30540598271047e315c0ee82370e6a35dc364910100ba0dc4632809718c1024662f8045176a006c60280e900f62e2c633800b011e057471a86fd0e1a0524048810c8037091c1fa801b18ca030e06780d88037)))) (q (q (q (ReplayFast.packedGroup 6 0x146432b80c310021f8c24c8e4482831a1c4ab90e9013904de2518ef511ea136c5224131858e2672096c52100a620242e386be824b267402a9006822f0c9c0dd411382023ff4086c203005903ee38880ba81e71ecc101853e80af1a3402b905680432ee4010405b8cba016a025c2290095025e319809681e30f5c0b040eda0b2260a075d0590615039604e89a081c7178c39f40d98cfe2d7a059c65919ed025e31681f080e3149c2df403384460a82016c02d115a19e44ad894d121e24bc4278942805b00cc0e5802d0982000c4ae81150cf2256c32983bf01861f6c3cf80710fba1d1c487810105960ac402a8c530c4e0acc0a1810100aa250c413811b129a255c2508c27091a032c01e8c7280e300b40e5803309820512019c67912b6037408a89430956000c4ae805501861f743d98797129a348449c803312b22fac0448952806700cc4928097084a246a016c115128620a419382f512b60154016864d0112179c6ad890f127202ec4ae84d903f60e6442a909b123602544ac402d85ea256c02a81151286254c0388939192e00b2038c2f512b6015408a890f011a254c019895b064e250c0e58185020201c44ac864103f6255c79040718cfe27dc28a861506b617342408c38806700cc48780b3022a250a019c67912b600cc06e890f0166250c25c894d095201c402881170b56164c1788cbc80e300cc06e894d0952243c0ea86c103f601c44ae82e51056246a038c90f0166250c60084b903aa20a422d89f28067243c05989430ae2300422284b900e222b44148c0b08ce24e402884dd03f62f845ed803303d20c740f6891a816702cc33c895a816711e44ab8c2d08f2255c5f8894d00e2036436083250166256402a866b0fba1ecc3e1886b127223044ba8952816719e44ad8071105201540eb80b312ba0b0c49c40b380aa1b0441483230166075c679862d03262572038c5d706d6343c64b81d912b60154178807081b319f45ca895c81a70cac2a540c98c860cea061c0551b190306176874a81730ab431f40599d6a083201cc46f1f023e1416e8173215100de3268fe280430254184401d9dea3c8c7c0401b817a36740708e8316c63ada006ca8d065627aa001c00d104a000a006c00d000613ac35c823b05a2198c7af802100360b34688401b80063d7c5bd883d0d5a006c0018b7b001a329430384eb0d721ba411d82d10cc63d7c48e88c7034e1a4c5bf401b801a000c3318f5f05a200842758ca50c0e1ae411d84d3034e0362006c00309d620f47af90dd001a007477084cf006e04e40968113003500de28f85e70f950076001800d0a3e193427590dd0d721ba441e8663026e12e4834801d13ce1f2c20d88c6803b003435c858a801b197c0018ca50c0e13ac35c86e9047620f43318f5f09e233543f8800d16ce036c500861319da04e409681130036133c6868ce10066092c2fb8ce100660b7c5fd88c680371ee41db400d89d61ae4001823b05a232947af81d320d1000e32f8ceb019241a406981c109d6130400180b9217218340a780c28007199406490691ebe034c00d80bf01b6038c2d684eb0d721ac407580e513ce33ac02c81c1098221cc00e8cd511922e342048deb04ca1a4c31f8477099a241401b80090b4234e40018133001a321c0f08c6a8007316c508874300720304601800317262e443928b9881d7032483480d30c66171407140e58e2a33ac7af801d019241a4069829901b344bc05f40d389d6110422388e0803b03248348ceb088e039467580d3019241a406c888b036e13ac86e81c10d7212e42608efd02322a5c85c80e1003a232439b826481cb036467580d3019241a444581b71ebe1ae421580590f090366064906901b207047af86ac81b3034c064906901b21c5c22380e281b341a40e084eb0c6a133c06c8ce081c7006c306871681b312e436240d3819207048348b9509d6034c31a862b0d52133c853844102ea2ecc06c84c101c6182c23440e3819241a42758635099e110435c86a7218a1a5206cc6b90375034e064906909d63d7c00d871701a6133c85381a102ea28040928ef30b82356c654864d0012168401b80d796960f145a040d3819241a438b801b09d61ae43588f5f0c5e034c0ba81a702e61a5c02c81250b8637aa069c62f01921c5c00d84eb09a604942e083271ab5032638a8ceb09d61ae466a84f11ebe072c5e781d28187222c3064039807200fc5d040c1912630ea059c323037502ae227855281530c7c2a140a789b6304a052c0550cd9027604e899d0cfe01ec2ca8055109e261c4bf84d907320cb43aa89a2813b00bc32685df1a3202744d1802f00f602ec420809512d202944b8884f130e138464a8604814b264404e89a312e22104017807b017602544b4820904161f4c329884f130e129c33786f50fba17ac268875320a6423204ec02f00f602ec32688410d720824105858b0cca229a04ac5210056082410582c1081200d203dc07b05b600ba049c5e5073901ee4278987192a01ea041c64d0bca093a03dc02f00f61934420837b0d72268c041815706863f2a041c31f0572020c40b8241047a2d9c659831b011602d2041c2b900aa2674326832906821fec6428b6709c2147c7658cb319e23e3c3e98905043501ee4ce884f12d2015433887dd010622ec29c80930fce1d9c3cb8753005e17943268987107e) (ReplayFast.packedGroup 6 0x1ef4672810714b2267447586f71c59041e3e1874702ea25ec4998a1b1446235465f8519069e083c2f685bd0206041c0a9855682eb1f0c2ed8c3d181a23c40e488e882db0ae401091130c9a276c40b8d1d065205540ac816d041607d454b8b6f0ca20b5c173816900aa073c0d8813c82db205c18f85e704ce09b405e880e82d7288452b8989187a23ba0b4c1630f8605a431a86610cca288452b8a811312297c80d85db121a1eb41fa90250e7105a615c91130c9a14943ec416382c6082c36e41638572058c28f8667222619343ec416582c622c2052c6670a3e056c05291130c9a0ae43ec8163841207e2052c0a50112058a052c09d00ce1f743a380a5017607ec6c389b2814b027403387dd0e8e02ec0fd8d87014a42243cb89bb1382348406e4163814a027403387dd0e8e058c05d81fb02bd058e2f2851f1926029404e806702c31f743a3815f9b0e271a052c09d0a3e199c03387dd0e8e16dc0fd82c5055a2fe2033c06700aa363481380a482b7082c7c780ba80cb0194361415180ca201a0a7c0650ff1052603283b2828b01941fc40c380ca252a05cc0650e5902560328d50802b019400a408380ca1b2203dc0650e7501b665683c5196901ae4028f8080c7040403140698c8e395a032c14500ca1f740528657018622040a280650fba019e3aa80a480cb0194036814500d227c40618067014901a60328753028a029432b88371792212a033c6571101019641f875317922144032821f00d90196036874700ce0514010831f0bc61f6c67280650c06438c02881fb1d6a0b1431282ad0c363bbc768815906522fdc4fd86a30bd6263c02a888906ba21b2033c75300da01ac033886702ca087c424406780d6019c03d806d043e101483b815e80cf01a43a9871900da019c4198bc902d2211c301880c80f701ec0a2406b829210343a9806b00da051405d80510c060582035c14f0ea601b4041806500d201ac41d864d0a42082c10480950fa620c47788843060a199405c414f829e01a43a9871900da019c5e4816902a20584301881482a301b4032809510a1053e206875300da0514032886f017620d45e48095109105263c481630292051402a878902c617743a9806d010601a40358ef110920e6426e860310210526001887480db01b40a2805511220524766406d9122051402a806d02931f143ef815080db05240a2805500da01ac44288690176176c0fd85bb0c4a004c647883e829305140418351000605244468667110a227428f80c30fba1d4c0a782b9028a02245fc887d103221c4497807a829301b403585bd1139020e04181490c9a12d442d4083828a020c061885b02b60ce40b6816b108505b6041885b028a415466b888c82d701a4035816b105d056e0a2808302b505ae429820318e905260a2808300aa052432b8876829319b40a2408390b61f743a987c3010605220b2cbc91069058e03680670bba105a0afc7530e3201a40338bc902bd058641d8bc9109905260a2866918920ce44288bc901c9020e0b087dd0f861d1c38c83391b2e20fc448808303f605240aa8818829301a4036806700d605a416282cb10e2189408085bb01da0522041c145010602ea0b0c8510fba1d4c5e4809d028904b6122821f0259057e0b4880a82b701540a8c0130ce1053e034806b10a23bc442d41498bb621a20a2c679112d01c6038802a8287130c69740b1864e07342838600815f01cc03a80af016222620a0cdb504dd032601a82bf21d902ce3f48ac280ef28c40448f86808b079c359400b80160cc2009cbe90166129c52a80770166129c2ce80130bb2011203bc0b3094e167403b80131496050402240b3816601dc0098055019229ac0a081430d9621e419685350ca9050e0a1883912e60cb429a822a82871c3c28484d7090a24f2064c0770026015453580c902820e62064c0c90e5d05062ec8c2a81931dac52485d90e1e121426b40b38006187a03bc0c9002601545308bf1000605042308c0b075a17947d2842913c20fd403b866d013a1f743f187db0e321d1c3cb87c30f7a33940598a4511ea29ac5398a67021205a428c85ed0b7a0d3c2ab8e8f02d6304413d81b50d9d02ce02a84a714ba29540598a528283000c10e80c9002601540288d3103f60502064c143019202720a1c0891a610326530800300260154064801300aa0e6464440c98cfe0cb4064843903f612ea0a0c0c9013904de16580e4802705140a18003026e01543348115148a195c33687db19ca004c2528a5908c2302c84e89d909c21a848088bdd1371004e2518137000604540a181cb028219cc2308e130d1e004a0a0c13700aa051408a8143148a195c33687db19ca1f8c3de84a9016603745298fa5028230aa0a2c143094612ac2538a0308c205142f28fa51905051661484a7000601545358483090211e427d87bb0e5d050e02a81450292050c26c84a7144e13ec51241438286261c0a28143185643f40164149828a050c001876b029e129c39790fd1289051609b81cb0286000c02a80bb03f605140a4814f094e195c7a38bca829f292426c8a2c82930c840aa82b90302094c18c4145817607ec09b81cb028601546c687dd0e8e02741658d8702023f5c49b41439df204de09b84a31dea298209bc4a31dea04dc253800314ba04dc0a08765094e29540a18c2b1f4a294a0a1c0550bda)) (q (ReplayFast.packedGroup 6 0x1184348850311e62b540008ae7007a0102005c0010d160044573803d166a001458f86930016140c1b48ad506a6010432789db0c9a0f8c5a080dd07160e344e9400b80760004345862b0d6200445ad8b3503362b9c01e8005163e08a413b80cd16ae04245a5844306ca0624070800b0c12039c5874109879610ec11a40e78b5a012a070c005163e2b9c59a8b5b16ba0334114803d04ee02ce0cd843f046900ee27e800500222c7c0008ae70452033459a812715aa010401d805f077e3942041c005163e36ac59a4041800a2c7c11480cd01ae017c01dc6e10e8236aa008c64d0c96168a007c0cd031a0d4c0df40018076003c08080110b06020c00080050c9a1a4c325864f0d22079c70b80451df624b4147805514b604240c88507069a04ec22183f08077003c0088083000219343258041219e04cc1df854d00750106315863105de003c08080110cee160c041862d0c5601042bf857d07c60d9a007c0110c9a192c86780110cee160c04183bf00020014316862b0d1602cc1f180e10afa039c0958135001e2adc5668aed0196089c1c08b130a1603c63458299035e32da007c00101060efc00880b307c603840738135025618b431585830afa153433b864d019a08bc2c386d90dc2354c3a082a30bf2033400286930d2209ac5858aeb156a2b2c06d91050702062c0078b07023e281424d8b0c81cf15340028aa3154e2a8401f80aa81c30014326857721ca2abc5518aa704f21c1a059c583000a18b4315864b07e215fc09c813b05a601541788aa3153e2a941a989ea80830044019c64d02f1004604180010d261a2c348801107ca00cc34e8005163e04ac561864d21ca2bfc09a87d115a900ce041801107ca0f8c000864d00660e9c712403387ca0f8c5ab817722061214080803f077e15340198ac3027e126c27e8b5a806700140708b1e8023020c1df80010d261a2c348801101660fc2008c083077e193432583e90b4600cc08d854d0c9a3d4400080050d261a44020813f0022079c496828f14162aa41d480e68023046c09f80df0c5a18ac3188581088e0042073cb55224a2aaa020c64d17463d44002862d0c5618c4349868b0c9e1a448728ebf152e04d42c0814103d23e0c22380db1dfa281417740338c96193400085a30a9a2e8c7a880050c5a18ac349868b0c9e1a4402090e51d7e2a5c09581350b022acc0a081e91f062adc55884470066036c77e8353140a2ae2020c64b0c9a00042d1854d01060efc0208aa7153a00fc0028aa305b202ac55040418c96193400085a30a9a020c1f483bf00762afc55e813f02ee13f4560403b8076001416c804115e602ac58a40418076001416c804115f602ac58d404185b204bc01d8005090a03845668aed01e21b6436d8d530dce2e240208b0304a62a4a070c12f0c9e0bc416c82d50156276c57883531591020e06e910b01ae193422183a70769000659180050c9a18b4315864b074e2c4401f8083165616ac2d183e5077e153459280e1000216041118e0117361b6421a8d53164e20b458284610ef103860028b11019a14cc3938b2e8157088c13a89271c01020e0028b11006308bc0164005833a001405580e1088611a4326819d000a02ac72183a72216192c686864f01ba06240be859315ce1a4439e8251161e07742818ad5019613d45ad818f169e10dc093836f003e00c422186930d1641dc08c869d161e1a440018b2b02662b0c0738083012a0bdc1388e6316b902ae0558005033a3434326864b0b262d3c5a881a91681067600280dd2216035a0c4c3df07ae2d020becb3d07b22d5a093c03f007a2b7206bc0d7079a078a055d10b000b43dc055800502fa049a002c2f10009060e7568b3082fb001405586930d160a2c3ae41278d1613040938cb6800b02ac3458d9d000a0a242608cb6800b00142ae82aa800b0a34315868b0c5a02ac002864d0c96168c27985fb0a1d02ae0ea8d9b05160a2431586311bd100160558183000905ee2bf90ce800b00140bd80ab0c9a192c31790cf1cfa05f42268453099d05f60c4800582fa067c002417d877e1a4c3458691033a01540bd8b2b033e02cc0be419f8c5a1a4482882aa833b02ac0c1c0e107dd02ae3168691015641440c18d9d017a157405f4199845a00b20c1c69101561934315864b02f6433c5e0818882f70bc459540ab877e1a4c34586910156004c02a8b2b16ae02ce09d813902662b54059869c8157060c0cc864d0c56192c1d880ab02f506660c18189855206220c8c64b120d062615380bf067a0714349868b0eb9060e2ae80048303192c51d4005817a3674326862d0c561a2c32580bf05160a3400286af02f7433c0bd417d802601545ab417b8c9618241af8b5c82f3192c867417594f217b453e412d863e04b20b6c6f903620cac180416b802642920b4c2031fde1a6c7fe41638b2a361c36341538956029a03cc6431b1e019a01bc03702a617a403c415386460d5c01b80511ea20a92083c021063e444c2f387c302c605b41188241047a041c1a28fcb0652054c52a872b0dee293c1fa85b882a7406c65486f7149e26240b587ad117a2362083c107017605540b6830f0482058c010816b063e0ae433082f506262eaa083c15502b205b4120823102c60ae401091130c9a07ec10581f516de1f4c32886610cca05a44c4901b00ce015400987e30fb6) (ReplayFast.packedGroup 6 0x221c7844001805a003c0058001000a1934325822f04462be457f85ab077e2bfc2a68af322021b6437187710f2a07bc57a856301aa2c02002c011000a1934005800f0002192c5818aed0f6a089c58f85ab162a00fc1df854d00ba1b646a98b8880230004002801104a600c458c8a93003e2c52018c02d0022094c005800104462be45488af3003f10541e98dac8023002c01680110452088c56b4011800a2b6c1108aec801f002c002864d0c96168c8678b1f15fe088c016400b800a1a4c348800b1e8a099c002864d0d261a440f3892c80170044007800b000219342b5857716a22d74016822916562b9c1ee804505a60b645a08a99166a007c5614011801e002c000864d0c9600445a28b4b0aca16ac5a683bf005a08a45928adf008a0b4c16c8b37152a2ccc55e801f882a065c05c401180160004008856512921162008c00f0a9a0004326862d0c56192c2bd85ab077e004400f8b43007e07bc3b9877b0dce1b8c74b803d15360114574401f885e001400087b5001e153400f8ead1645007e21782d305b2007c7568aba803f10bc0c18279085e065c0a481450172053c0a887fd167e1eac206836f1672112c8a285f4802300143da8b530e4e2cea007c00b0a9a00040028b1f163215ac2b280cf162e2c841e48b1105a60b645898ab7050a065c0a88b1480170004002864d0d2200c458c800f008a2c54214800b1525003e002803103322b6a005c41500aa0602000c00f00160004002801116362b6c58a822d0a6e1934325864f128d0046018800a801f002c326864b0b26002c2c18001000a1a4c348862f07c6003c27a801f088e0044137826701b600cc2ac84ce806718ac31886930d161ac48758347183d007e1f1800b0b061934316862b0c9615ec86740118066002a007c00b0b061934316862b0c9605ea005c00f077e002c1f48001024e001458f8ae7007a1b643b884f507c60fa45a58b4106e20efc5ad843b0746127c56181331655002e317800b08821114267400b801e0004326864b00162d5c57183e501ce168a005c00f077e002c00080050022007c09380430076012c02086d900be2b6c7008ad680bf0efc002803d15da08840304041800a1dc46a9804100e608a4066803d220e1b840508aea8083001456d8ad715b2088c416403b877e001402f86d90ee2354c0208adb15be2b5c01d80cd04460a0c14c8ae880830efc002804100e72c5c5768b1506e208840704041877e08a4883804115e60dc485e8555074a2bdc57e843d00ea03c458040438002003c0058011003e049c1df804300e60b4c025805f0db21dc456780cb164a2c8c7568555087a2ca40788b2e80bf00146b48acd007a2b1a025c0df16c9010e00286930d22099a01ec229211500ee1df8adf15ba0dc485e8555074a2b84572843d00ea282c0788ae8803f004400783bf0016000400283e5163e2b9c0938229019a017c36c86db0e06354c373910715fe00ec587804b0b5a15a400f8b5d0b662d3a01dc295000a1a4c348803b01b609ba01dc0730a2639fc1e38b5b15861d7c562401f800a0f9458f8b9f223210340218a988023003c1df800b00020014349868b0d22153400883e522062c7c57381270452033402f86db0eda42c41de8b4f003e0dbc01d869d090a0e5420684131532036c0478b7d16c2099a01dcb4f0c9e18bc362815d16e22a640b984d48023003c1f8854d0021003e326864b001e16ac01d8b56801f03740058001000a1934325864f0d2216ac58f8ae70452033406b8b4104ae07dc70190671a0e15342218005163e1b6436d8d530dce441c0218aff15320a542bb80db21822d7405f8b4f04f2061c761400b801e002c2a680050c5a18ac01e80ab077e0f8c1f4857f169639f45a08b1f052e0dc411480cd1d221b6437087710e820e9485e843b169e2d6c03a8a0b01062b52055c03d001e442c5958005163e2cd413b813b15aa0d4c5ec4041800a2c5c8838af4807b003c000864d0c963274573400f801615340008005001e01041df803d15b62b9c56f812715ba0dc405986d90ee20e9421e8ae90aca02ac56b40b3800a375c56d403d80820efc007800b0a9a001401e80c3162e2d2c5998229019a09dc02f86d90dc2354c3a0910715ea15945a680f701662c245a48073051e282c6d58ad2818700f4005800f0082039c1df854d000a0fc408c8b31162a09dc11480cd00be1b646a98109167e441c5798565168610f406184fd15a104260cd8108823300f41df854d000a0dc408c811b04422c445768565164210f41d2877b0dc635a45668135154605dc27e84991639046e01e83bf0a9a001403086d90ee2354c1d280e1087a2bb42b28b2080c30efc0304119845200b2073c3bf0a9a00145ab8b1b168e00f411480cd167a017c1b886d90ee2354c1d2843d16b2159457d80e183b63f02020c00f0c9a192c02085ab16ad010606e83d707962cda007c001001e193432583e50b55003e5ab803b22062b9c01e8005163e033411483bf00be1b7c3d187210db61b9c59a86930d161a442308041001e1a7424284b300a2057474e8e2704262b5454c816f1589003e00784fd02522d6c24d8ac2801f001458f800f166901060028b1f166a1a4c345869102ee1a7402081ad001f003c56a4041800a1a4c348826e8077062406e400b80222cd4005846101ba00ec0c48b568077))) (q (q (ReplayFast.packedGroup 6 0x1f743e187b300aa005c018860314aa2974803800f03f6294c33381f90572444c193901702aa008c1bf80b913b60ca465582108063002c651800300ce1f74321879d0f5a261c874891500aa019c3ee87470ea6005c001802713b6002c651898721d20c9c0b68944802f002c02881fb00aa03e403387dd0016190c2ee88a90189002e01c8003002e00c400580dd013a019c3ee87970e8e01542988643011a017c02285d901c2305a02fc00300ce1f7c32184ab20361b442ec8a54808b188c80d87ac807301ac022809d00ce1f7401c81fb172e3ff201cc5e900d60c7c15c911300160154298866904de38a4045824108e600e424885cb01ba01d409c88f300d9005e03582b9063e444c00580dd013a01542f485310cd21a1c3be81fb002e017c1378e29011609042398039092201cc03a813910e601b2039c5e9063e09bc0458e29048200e488985ca80bf005c03580458bd20c7c88980450116021412880a301be1082022c429011e3bd200bc06b002e027402a86870efa07ec15c831f222600c400580dd0bd201cc120823d00be09bc04580850fa630dc33a82ed0089017e11e8003063e17a41288429011e1174232805f1b0a0bb452a8a8909560e3c66040738bd202cc06d4017813a0154343877d03f601ac15c831f0016037403387e70ece1f743e187b30bd2381c00b80b313b601cc40b8d3504cd01ce2f4831f222608c4120823d194e0fd46b1842700be2d9c04580ac802f019c3ee87c30d0e027402a877d03f617a403582b9063e444c00580dd0a6219a4039809b084e022c051824108e6005c24881110272030c869806d8b4201b2051c2b91d6e331c5b3409b8bd20fd420e8e85194d01ce2f484210852022c04280de80d7002c06e809d00ce1f743e187470f6601540398687070a1df40fd82050136145428b80a301da3e04035810107ea0a7c16340a38136019c3ee87c300e61a1c28a809d00aa1df40fd87b30a2e002c06e8e0703fe08141c290fd0ea61d1c2068d8902023e0400180cd13b6028c6c4810301d2417c47840a3802a137c2da89448137027403980550d0e1df403387dd21fa1a1401887530e8e026c07880670fba1d1c04e80a3172e3622051c0311391026e03180d680e7026c039803114d5026e0338cc90fb901ce03980670fba1e5c00580dd189612a4018809d0d06235c1a440738062019c3ee80731fd217644e4407380ce1f743a3809d1b0e080c01885311a1e17ca018c5310062033c7c2808b041900e683380168063028c0188039014619040518031014616b404e80030016037403387dd0f2e1d1c02a80e7071e026c07988f7115e228c03988a081cf276c4dd8003013a019c3ee874700aa361c7f781ff007a2512051c00b0cd214c42d5809d00aa0bc40868c4c8017002c086809c8017039c051808b0bd214c407b82450672002c10680da81ef019c3ee809d1ffa1d1c6c3808d174e1a6a078c941123e22aa076c08d013a019c3ee874702d200b2073c08d174e027403387dd0f2e1d1c3d98055005a080c803890301c3026c52a408d81c20c9c0468d2881c3027403381130fb9037e2f4903f16ea0ffc17640d78406246206ac3610171033e1218170818b22dc3d6409b8466136c295407383fe00f2013c6c1064a026c08a8be506d600fc0138883029a0cfc12d805c804f0dac5f286c1013607440ae83510b2616ac61a802701061c7c38e8d770dce01cc5d080c5218d01ce039825f189e341c64c40cb80aa200204fc0d5000a2934019cba701ba298c04f8a75073e032c01984b70d7a3e4a065c31f0bd232a406088f30b420024304817519bd027e04f831f0bd2438c889846f0a02028460e409f8cce0ae45038a2f00062fe477a8a7d06fe128c25b88fb183229ea019ca75140e29ec03387dd0fb61f0c6728995015229f2002c0d5013e00140198a5b014a0014529831f0572296c02a806700061f743ed8a5d149e1f0c67287eb1e060ca437b8817075a08c41fa85bc813f035400280dd0196294c28c867914b6000c527809e819702940658a5a813f13245224005800a009610580cf01ae444c4524005a226033c06b88b10bce413c00284930bce027c19a904f11662dd2002c865019e0ae406b831f0626444c4588005005a179c05d88b90b520484012835e81b70c7c75b8b8e81af179c18f82b901ad035618f82b914f229542f380cf01aa035e10482411e623c0407f40d5a22622c406d80ed174e03540808a8701ca0bcc06b40db8bce0c7c6549113150e039405d81fb0416035c080873320b600d206bcc8100cd035625e8490819f444c15c81651d9503362f480828197179c2cd40639b0e36240fd80628003000408b40c780021bca061c0010a5103060008d5a817300043ec40b38002093a055c00121c102860008422811f000428240838002346203ac0011e1501ce000826280c300040f5405f800233fa02ec0010d2d012e000863e808b055c2b740438bc6444c3a58245018228145c240418dfe32fa00ec01d01c900fe00086c119f900f66c687e70ece1f6c67287dd0ea6417c64f86f90d42368c023819504fe034421f82ea80770e3c06e40338b3e198425f4031818e0c7c122814b1d6e3882014c05501f632ec5dd401f80020dea008ccf30929003e2ec80a8801714bc1248028800b12544a880050a46172a002c2b91d96) (ReplayFast.packedGroup 6 0x101c3cb87470a9a00142d6802d0c86294451989c514ca26642458489055e080432b81051b0e0e1c3eb81fd0a3a0052002c01d000a00440018089006e004c3348a5d12124294072401d8022000c05d81fb000a28f400e80dd00ce1f743cb87470016268c5398d871a42027c4e6401d9a5a02ec0fd8013113e268c27288b917490016008836b003a001404e80250d0e008c01982810fca2702019c0551b1a1f743a9874720da0abc48180451199008e008809d003a01546c687e70ece1f743a987470066008c00880390d8d0096008809d003a001402a8d8d0fce1d9c3ee87530e8e194c33e832d004a00cc26e8023136600e601b89ba8047008c30789da8067231401188ec804b194c33e8055065a36343ee87530c862ffc48188cd118a326c82f8047193e11fc2d882fc800b004400e80551b1a1f6c67287dd0f8619f400580a5000a00945ff890301522402012c0110016001404e802d003a01546c680a5004a10343f187bd0d0e05ac48189010bda0d3c107801311ea3244684907b00b604140858064804b444c02a8d8d0fba1d1c329867d017607ec01280dd1172041c0198765065900ce334813719b60392012c0bb00aa002c04e8025000a1d940a987cd073100760088055001600cc05d81fb0082037404e8855003a0014052803900aa36343ed8ce50fba1f0c0878a37015228d200ec011017607ec02a809d10aa36343ee874702c626cc087801d1375010602a8011006602ec0fd809d10aa00e40088033017607ec02a809d10aa0124233845f0bce0c9c013806f117236343ee801300d60ae41768041102e04041298d28809300442f38327004e01bc45c8033017607ec0018055014a027442a8039009101ae49b8e2c8093027400980551b1a1f7433e909d0396138480880cb149e01040808fd7136621ac5c3403980aa36343ee87470cd21b1c09b81010fa900ce0448010803b007401b8010803b004405d81fb00390046035800b14f200e4008800b0066027c00588fb09b613ba008c00b138600e4024800b00aa36343ee87470cd2190c47d80e500e630f48368d890d8228bc52681010021012602a8d8d06460124039c00b0cd223ec07285b513c901b62da89b6807300e480b803900d60154005809d1386018e6c687dd0ea61d1c42a8063122d01ae001800b14f900e601c80670fce1d9c3ee87530e8e002c4cb89e500c6012415c908702aa0ca46558bcc8073000c0058a7d0072281c19380670fba1d4c3a380550016265c517816d0732012426c809e80bf002c19b40498016270a022c04905fd007602a8669003900e600589e48047361c0fd8022806f2e9c33480a5005316a40754023805202ea005c00b0bba0274874802c801f01d4063400b8016003c011803700a2015403381fb0fba1ecc80389d7067228da01bc023001e002c80b89d68047008c00589b3147a02742cb802c8047003c005803713ad003e007800b136600e402a800b0a6227c4503809d0efa07ec80a8050801f008c005809d008a003c5168657024624ea022c00b00a2244c033400f801e178c19380c0801f0274005800f00ce1f743ed8a29146e195c2c84039801628f4011c02300aa36343ed8ce50fba1d4c007800b13660cbc04e40238ca6002c2988023140e28dc28a809d18f600b2011c055001e444c3a583290fd617ac3d48ed70c7214b460e4017820234a2007c055001e00e40118017001e002c02289b30cfa178c03387db19ca1f743d9805500161d2c122832905f6180c02881fb0a7a086448f88de808b008c001806b002e003c03387e70ece1f7402a800b069626d402f82b9008a2ffc30188e2808b0eac07c40238006003c0058045004619f46954023801e01cc03387dd0f66002c2988a0700aa000c00b806b00da14ec23e84870a7a07ec028832707120e4c02287db0f861d1c3218f4b00f2194c31482ad13660c9c03387e70ece1f743e1800b02aa008c18c8329068208c412085450e5613841fa80b7194e084465589d480f30c9c4da8a3913020ae40aa8023058e0c641a082b30482059c3954073801614c4503807880db01140058531140e019c3f387670fba1d1c30e86250a2a26c44ea8bff11ba2fb40808130808b019c3ee87b300aa047430b861d008901ae00780550072002c0a6800b00aa019c3ee87b3001e00c42988a07002e07ec07c90071362405c46e8783133900c62f18082802f005c2f180830d02003c03387dd0e8e000c005864300620d2c3d684d91302361c101893a80bf000c4f64031801e015401c8017001600c434389d70bc6019c3f387670fb633943ee87530f66015400586a12082368c02380d309c206c414d85eb0a7a1ea40fd80b100a100c634080670fce1d9c3ed8ce50fba1d1c00585310c86275c35090411b46011c3d6843f01a2063c13c807b1fde188200bc681001e019c3ef800b0a62190c50380170062194c0228a370da2015403387dd0f661bb41c48393200e194c3ed800b01b2077c15b89d700ce1f9c3b387db19ca1a848208da3008e10fc068818f04f20252022c0670fba0e443db80908063002c0018055001e00c451c803989b221ea018c00b0006015403387dd0f66003c2988a070d021d1c32186ed129e1eb42438d891301005e00580670fba1d1c3d9814d03f6361c092400f8016287c005800300ce1f9c3b387db19ca)) (q (ReplayFast.packedGroup 6 0xfc00480410002039423680251b121d343cd8c0b0076123a001c005003a00e426c8647000e000c018867d0d121d3c01380e5003a001401b906d148600aa002c0e50016002400380550e9200ac0018004801700b4072803d0d320074003801100560034005803909b200bc3a4400b8d7600aa003c041000e000c018865b00160014015803d0656005402585210072039400781f31b1208c43a2900300a5003e01780628017175c0414007800600c400380010bb200cc20280410cb6007434185d70106003c01e802900560cac01b800b0bd61a7c3ff891f01c9002e2eb85d104620062003c007006601040058017006e003c01580030062003432d80130d3e16bc00cc01901c9004e01e87ff10061d1c3a987670c1e0392007c0050d72007a003c0891772175c00e821f006e00ac07285211f1e41b43a284050ea2174c11882431d9e051c5d684d508ee00d2002c04505723bbc003814b000a03bc0278048800b01140038785048a0c7c75b814b03f61d2c15c8eef0bc6008400080110012003c16b80bd1132133403080050a4e433c0728059080a008c025867d060d003e02280070f0a091418f8eb701ca003c6cd813c801f0114003814b03f61e1415c831f0e96178c010800100220024173801b1a46012c00985270b46433c5968306800f011415c8245063e3adc3a585e3015e001c03f82ed0086081c2fe4007808a011c15c8eef048a0c7c75b85e3015e012407e80f5001e025c003404985723bbc122831f1d6e178c057885900e2001c266800e808f011415c8eef0bc602bc0ac82b9048a1d2c16b85e30026216402680da808b0084022804700660004322801100120be401b87a70da21f04693879901ca040c0248055003a23946088205007601441c485e908c2059c210404988de04345db402181ca213c0088649001200840198047003a01243d687ed0ffe1d84008803700621e0c05481fb0dba017a024c2b90042015c7e58817047a005418f8baf02ae012202bc021002a0c7c5d78343068201265b385e7016a108404283ff017d00be0128101039610340018049064e061401785d70096211429082530a9101260058327005f00940018031007a04040e5802f02fe051c0aa802b1f020074034875720be0392017c67d005b000c018401980c607ca008c3211f3205541908f49004e00641908087010200bc274802d09da0042016c0270032021c0178081005900be81984d108ea0322016c4e9059e055473440298d3200ac006803d0d760392012cb97004a050c031402582024184126832503a21b0401283590bfd00961b6825f00b9002601480091eb611bc05084b917dd00260168029004a000c0148ba701ba017c017887300921824004839f008100be0148f5b1f021d6419940098b42002466f402d8072137401b4029803a136c01b4025974e00a2011c025005e016c0118057005a17741644001800229ea006c0010019018e000809880bf0004540405b8002162202bc001038d01560008c3080a300045c1404b80021842024c00106bd011e0008a8a808b00045184041800229c201ec00113d500e60008a3a806f0004483403380022a1a018c001151900be0008a3e805b000452f402b8002272a012c0011349008e000890a803b000452d4017800200540498a30802b00047c34011862e02fa005c00100ed001615c804a8003019c3ee87470002004404480bb03f60c9c00280030c3202744228253002e0b2a000c01d000600540088001001619a48678a7d1386018c072401d8016005400883270006000433490cf14fa270c07289e51d920cac37c84030fb9005600886030009004600e8051002a001400882090a42056c5dc88a4802b00142f180010022000c096801d00a207ec04e8023187e0052011c003000210e400285e3002204b400e805103f602740af80230e9e13143f384a70b1a19b2011c0050bc600040088003025a007402881fb013a21740018ec90fba3d844dd401d800a0b6c008401582c23b22008c003002200c40024011813a002c02a801d002a004447e8a510ed6029a00ac0670fba1e5c04e800b002a008c461888f137d008e03380150fba1d1c04e800b1b1241b42a080251195007603387dd0e8e01540058001013a0074011802d13c626a44ef8d8703f600ac028402d80ce002c04e80250b6a270a015c0050bc600043348ba701ba169c47984a900f9009603387dd0e8e015404e80050b5a00b400588c31b0e07f401e402388f20274000800b0cd229dc4e28a651b1204045d3905b01ba169c1dc84a9073e3cbc66c401d801629f4008c0050e960ca418f824500ce1f9c3b3800b0bc622f42f587a9125a0a6c1aa89e48003000c0528011000a39842f1801d057a0aec156863d00ce1f743a38083005e0b140fd8051000206840718327058a0b1c0fd810100ad0076008863d00aa029400285270016064c53e4015801629444ed898500da239a008c005002239842938667019e0352008c01d0022029400580151855007602a80a500161a1c00a800300be27fa008c0050a4e199c0098011002b0ad400240118016029400285270cce012c23580670fba000c00884070bc6019c3ee875300aa149c0058083181a005402985eb1386011c4f240158106002c118862113860abc17f89e480270c7c01582450155004600180a50016) (ReplayFast.packedGroup 0 0x33c884f0006000404980048003000c00286c1003a000400f802a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28134 : (runProg 6 (evenMask 217) (s28134,get4 s28134 0) p28134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z878,(R Z5676 u107 107),Z878,Z878⟩,⟨(R u109 Z1902 109),Z7300,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2865⟩,⟨⟨(R u86 Z287 86),(R Z4619 u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1146 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,Z7627,Z2147,Z2147⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z440,(R (R Z5048 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1470 u30 30),Z6446,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u112 Z2497 112),Z3415⟩,⟨⟨(R Z702 u110 110),(R Z5372 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1713,(R Z6909 u98 98),Z1713,Z1713⟩,Z2665,Z3663⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4172 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z5715,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1971 u98 98) u110 110),Z7437,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4907 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1203 u22 22),Z6118,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2213,Z7723,Z2213,Z2213⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z5117 u84 84),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1536 126),Z6530,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2538 121),Z3472⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1779,(R Z7014 u98 98),Z1779,Z1779⟩,(R Z2713 u120 120),Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1054 86),(R Z5755 u107 107),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u71 Z2007 71),(R Z7491 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2965⟩,⟨⟨Z334,Z4969,Z334,Z334⟩,⟨(R u121 Z1280 121),Z6222,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R Z7772 u98 98),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5153 u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 Z1590 91),(R Z6622 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2586,Z3550⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z5556 u56 56) u107 107) u120 120),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1819,(R Z7145 u98 98),Z1819,Z1819⟩,Z2748,Z3801⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R Z4504 u56 56) u120 120),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R u86 Z1119 86),(R Z5802 u107 107),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u112 Z2067 112),(R Z7590 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z370 71),Z5010,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1379 91),Z6378,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z7843,Z2401,Z2401⟩,Z3357⟩,⟨⟨Z654,(R Z5327 u90 90),Z654,Z654⟩,⟨Z1650,Z6885,Z1650,Z1650⟩,Z2644,Z3613⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,(R Z7219 u98 98),Z1839,Z1839⟩,(R u126 Z2806 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4059 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z897 86),(R (R Z5695 u56 56) u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u109 Z1914 109),Z7336,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R Z2872 u120 120)⟩,⟨⟨Z291,Z4691,Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5870 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z7668,Z2157,Z2157⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z459,(R (R Z5055 u56 56) u120 120),Z459,Z459⟩,⟨Z1476,Z6466,Z1476,Z1476⟩,(R u112 (R Z2502 u110 110) 112),Z3428⟩,⟨⟨(R u7 Z707 7),(R Z5380 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z6939,Z1720,Z1720⟩,Z2670,Z3672⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7451 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4912 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u86 Z1222 86),Z6142,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2250,(R (R Z7744 u28 28) u98 98),Z2250,Z2250⟩,Z3256⟩,⟨⟨(R u76 Z573 76),(R Z5127 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R Z6558 u28 28),Z1553,Z1553⟩,(R u121 Z2547 121),Z3501⟩,⟨⟨(R u71 Z746 71),Z5515,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u3 3),(R Z7045 u98 98),(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R (R Z2717 u84 84) u120 120),Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4383,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R Z5760 u107 107),Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z7520,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z338 7),Z4981,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),Z6298,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u109 Z2334 109),(R Z7799 u98 98),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3321⟩,⟨⟨(R Z621 u45 45),(R (R Z5160 u84 84) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1595,Z6642,Z1595,Z1595⟩,(R Z2611 u98 98),Z3566⟩,⟨⟨(R u76 Z796 76),(R (R Z5581 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u4 Z1825 4),Z7153,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2761,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4543 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1125 86),(R Z5810 u107 107),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2079 u120 120),(R Z7594 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3071⟩,⟨⟨(R u1 Z392 1),Z5016,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1389 91),Z6398,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u112 (R u109 Z2429 109) 112),Z3375⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1656,Z6889,Z1656,Z1656⟩,Z2648,Z3620⟩,⟨⟨(R u65 Z843 65),Z5649,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,(R Z7265 u98 98),Z1861,Z1861⟩,(R u126 (R u86 Z2818 86) 126),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u3 3) u27 27),Z5703,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1928,Z7379,Z1928,Z1928⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z304 7),(R (R Z4711 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6050,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z7705 u98 98),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z470 76),(R (R Z5087 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,(R Z6494 u28 28),Z1490,Z1490⟩,Z2507,Z3445⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6969,Z1729,Z1729⟩,Z2681,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4259 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5741,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7464 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z326 71),(R Z4938 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z6174,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7750 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1578 u27 27),(R Z6570 u98 98),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2560,Z3517⟩,⟨⟨Z758,Z5538,Z758,Z758⟩,⟨Z1797,(R Z7074 u98 98),Z1797,Z1797⟩,Z2732,Z3775⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4411 u56 56) u120 120),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u86 Z1105 86),Z5778,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u71 Z2022 71),Z7547,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018⟩,⟨⟨(R u7 Z342 7),(R Z4993 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1370 91),(R Z6318 u98 98),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7814 u98 98),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3327⟩,⟨⟨Z631,(R (R Z5164 u84 84) u107 107),Z631,Z631⟩,⟨Z1606,Z6682,Z1606,Z1606⟩,Z2620,Z3589⟩,⟨⟨(R u112 Z800 112),Z5598,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1830,Z7158,Z1830,Z1830⟩,(R Z2769 u125 125),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4579 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z7607 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5020,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6414,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R u112 Z2437 112),Z3382⟩,⟨⟨Z681,(R (R (R Z5349 u56 56) u90 90) u120 120),Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z6893 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2655,Z3642⟩,⟨⟨(R u65 Z851 65),Z5661,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z7270 u98 98),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,Z2840,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4111 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),Z5711,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1950,Z7416,Z1950,Z1950⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4724 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z6094,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z7710 u98 98),Z2194,Z2194⟩,Z3211⟩,⟨⟨(R Z491 u90 90),(R Z5111 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1498 u125 125),Z6514,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2518 57),Z3452⟩,⟨⟨(R u7 Z723 7),(R Z5407 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,Z6990,Z1736,Z1736⟩,(R Z2691 u56 56),Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4280 u90 90) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1047 u22 22),Z5749,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u7 Z1993 7),Z7470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R Z4946 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6198,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z7759 u28 28),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1582,(R Z6606 u98 98),Z1582,Z1582⟩,Z2579,Z3524⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5547,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1815 u107 107),Z7121,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2743,Z3782⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4458 u56 56) u120 120),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u86 Z1114 86),Z5785,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2053 u56 56),(R Z7578 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z363 71),Z5006,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1375 91),Z6354,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2365 62),Z7828,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,Z6698,Z1637,Z1637⟩,Z2635,Z3606⟩,⟨⟨Z811,Z5613,Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z7194 u98 98),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u62 Z2777 62),Z3854⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4600 u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1139 7),(R (R Z5857 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z7613,Z2136,Z2136⟩,Z3120⟩,⟨⟨(R u65 Z428 65),(R Z5028 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6430,Z1447,Z1447⟩,(R u112 Z2487 112),Z3388⟩,⟨⟨Z689,(R Z5362 u90 90),Z689,Z689⟩,⟨(R u65 Z1700 65),Z6897,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3649⟩,⟨⟨Z859,(R (R Z5669 u56 56) u120 120),Z859,Z859⟩,⟨Z1894,Z7277,Z1894,Z1894⟩,Z2851,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R (R Z5677 u56 56) u107 107) u120 120),Z879,Z879⟩,⟨Z1903,Z7313,Z1903,Z1903⟩,Z2866⟩,⟨⟨Z288,(R (R Z4682 u56 56) u120 120),Z288,Z288⟩,⟨(R u7 Z1148 7),(R (R Z5867 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z7632,Z2149,Z2149⟩,(R u62 Z3181 62)⟩,⟨⟨Z446,(R (R Z5051 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1471 u30 30),Z6450,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u112 Z2498 112),Z3422⟩,⟨⟨(R Z703 u110 110),(R (R Z5373 u90 90) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1714,(R Z6924 u98 98),Z1714,Z1714⟩,Z2666,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4176 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z5716,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z7445 u28 28) u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z318 71),(R Z4908 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1205 u22 22) u56 56),Z6126,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2242,Z7727,Z2242,Z2242⟩,Z3242⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z5118 u84 84) u107 107),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z6538 u28 28) u98 98),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,(R u121 Z2541 121),Z3495⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u3 3),Z7017,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z2714 u84 84) u120 120),Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1056 86),(R Z5757 u107 107),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u71 Z2010 71),Z7499,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4973,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1296,Z6226,Z1296,Z1296⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z7773 u98 98),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3317⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u91 Z1591 91),(R Z6626 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2607 u98 98),Z3551⟩,⟨⟨(R u112 Z788 112),(R (R Z5574 u56 56) u120 120),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1820,(R Z7147 u98 98),Z1820,Z1820⟩,Z2749,Z3803⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z4506,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R u86 Z1121 86),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2069,(R Z7591 u28 28),Z2069,Z2069⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z386 u68 68),Z5011,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1384 91),Z6386,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2423 u45 45) u48 48),Z3359⟩,⟨⟨Z657,(R Z5329 u90 90),Z657,Z657⟩,⟨Z1653,Z6886,Z1653,Z1653⟩,Z2645,Z3615⟩,⟨⟨(R u1 Z825 1),Z5638,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,Z7220,Z1849,Z1849⟩,(R u126 (R u86 Z2807 86) 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4067,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z909 86),Z5696,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1920,(R Z7370 u98 98),Z1920,Z1920⟩,(R Z2873 u120 120)⟩,⟨⟨(R u86 Z292 86),(R (R Z4698 u56 56) u120 120),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u71 Z1163 71),Z5871,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,(R (R Z7689 u28 28) u98 98),Z2159,Z2159⟩,(R u126 Z3200 126)⟩,⟨⟨Z460,Z5056,Z460,Z460⟩,⟨Z1484,Z6478,Z1484,Z1484⟩,(R u112 (R Z2503 u110 110) 112),Z3430⟩,⟨⟨(R u7 Z710 7),(R Z5381 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z6961 u28 28),Z1723,Z1723⟩,Z2674,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z5723 u107 107),Z983,Z983⟩,⟨Z1977,Z7454,Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z322 71),(R Z4917 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6158,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2256,(R (R Z7745 u28 28) u98 98),Z2256,Z2256⟩,Z3257⟩,⟨⟨(R u76 Z575 76),(R Z5128 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1557,(R Z6562 u28 28),Z1557,Z1557⟩,(R u121 Z2548 121),Z3503⟩,⟨⟨(R u71 Z748 71),Z5520,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u3 3),Z7046,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R (R Z2718 u84 84) u120 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5775,Z1075,Z1075⟩,⟨(R u71 Z2018 71),(R (R Z7523 u28 28) u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4985,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6302,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u109 Z2336 109),(R Z7800 u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3322⟩,⟨⟨(R Z625 u45 45),(R (R Z5161 u84 84) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1597 91),Z6646,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2612 u98 98),Z3568⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R (R Z5584 u56 56) u120 120),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u4 Z1827 4),Z7154,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2764,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4544 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1126 86),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2083,(R Z7595 u28 28),Z2083,Z2083⟩,(R Z3092 u64 64)⟩,⟨⟨(R u1 Z398 1),Z5017,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1390 91),Z6402,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u112 (R u109 Z2430 109) 112),Z3376⟩,⟨⟨(R Z678 u30 30),(R Z5339 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1657,Z6890,Z1657,Z1657⟩,Z2649,Z3632⟩,⟨⟨(R u65 Z845 65),(R (R Z5650 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u98 98),(R Z7267 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2825,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4086 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u3 3),(R (R Z5705 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1931,Z7404,Z1931,Z1931⟩,Z2877⟩,⟨⟨(R u7 Z305 7),(R (R Z4712 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z6058,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u98 98),(R Z7707 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z477 76),(R Z5102 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1495 u125 125),Z6498,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2509 57),Z3446⟩,⟨⟨(R u7 Z719 7),(R (R Z5388 u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,Z6980,Z1732,Z1732⟩,Z2682,Z3692⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4271 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5742,Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z7465 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z327 71),(R Z4939 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),Z6182,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7751 u28 28),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z582 76),(R Z5138 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u27 27),Z6574,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2564,Z3519⟩,⟨⟨Z761,(R (R Z5539 u56 56) u120 120),Z761,Z761⟩,⟨Z1803,Z7075,Z1803,Z1803⟩,Z2735,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4419,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1108 86),(R (R Z5780 u56 56) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u71 Z2023 71),Z7548,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4999 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1372 91),Z6322,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7815 u98 98),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3328⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1614,Z6686,Z1614,Z1614⟩,Z2623,Z3591⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z5602,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u4 Z1831 4),Z7163,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2770 u125 125),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4580 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z7608 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3117⟩,⟨⟨(R u65 Z422 65),(R Z5023 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),(R Z6418 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u109 Z2443 109),Z3384⟩,⟨⟨Z683,(R Z5353 u90 90),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6894,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2656,Z3644⟩,⟨⟨(R u65 Z853 65),Z5662,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u68 68) u98 98),Z7273,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z2842,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z5712,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1953,Z7418,Z1953,Z1953⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4726 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z6098,Z1182,Z1182⟩,⟨Z2196,Z7713,Z2196,Z2196⟩,Z3231⟩,⟨⟨Z493,(R (R (R Z5112 u56 56) u84 84) u120 120),Z493,Z493⟩,⟨(R Z1499 u125 125),Z6518,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2521 57),Z3469⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z6994 u28 28),Z1765,Z1765⟩,Z2694,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4291 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1049,(R (R Z5750 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7472,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6202 u98 98),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u76 Z2283 76),(R Z7763 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z591 76),(R Z5147 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1583,(R Z6610 u98 98),Z1583,Z1583⟩,Z2581,Z3545⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R (R Z5548 u56 56) u120 120),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R Z1816 u107 107),(R Z7130 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2744,Z3783⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R Z4459 u56 56) u120 120),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u86 Z1115 86),(R (R Z5786 u56 56) u120 120),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7586,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z364 71),Z5007,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1376 91),Z6358,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2367 62),Z7829,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨Z646,(R (R (R Z5190 u56 56) u84 84) u120 120),Z646,Z646⟩,⟨Z1640,Z6702,Z1640,Z1640⟩,Z2640,Z3609⟩,⟨⟨(R u1 Z814 1),(R (R Z5614 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z7195,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u62 Z2780 62),Z3858⟩⟩,⟨⟨⟨Z269,(R (R (R Z4610 u56 56) u107 107) u120 120),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z7614,Z2140,Z2140⟩,Z3123⟩,⟨⟨(R u65 Z430 65),(R (R Z5044 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z6434,Z1461,Z1461⟩,(R u112 Z2488 112),Z3390⟩,⟨⟨Z692,(R Z5363 u90 90),Z692,Z692⟩,⟨(R u65 Z1701 65),Z6898,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z3651⟩,⟨⟨Z864,Z5670,Z864,Z864⟩,⟨(R Z1895 u45 45),Z7283,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2862,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5679 u107 107),Z884,Z884⟩,⟨(R u109 Z1905 109),(R Z7322 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2868⟩,⟨⟨(R u86 Z289 86),(R (R Z4683 u56 56) u120 120),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1149 7),Z5868,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z7636,Z2151,Z2151⟩,(R u62 Z3182 62)⟩,⟨⟨Z450,Z5053,Z450,Z450⟩,⟨(R Z1472 u30 30),(R Z6454 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u112 Z2500 112),Z3425⟩,⟨⟨(R Z704 u110 110),(R Z5376 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1715,Z6925,Z1715,Z1715⟩,Z2668,Z3666⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5719 u107 107),Z977,Z977⟩,⟨(R Z1974 u110 110),(R Z7446 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z319 71),(R Z4910 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),Z6134,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2244,(R (R Z7741 u28 28) u98 98),Z2244,Z2244⟩,Z3254⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 Z1542 126),(R Z6542 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2542 121),Z3498⟩,⟨⟨(R u71 Z742 71),(R Z5417 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u3 3),Z7018,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2715 u84 84) u120 120),Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4374,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u71 Z2012 71),Z7500,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z4976 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),Z7778,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3318⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5156 u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1592 91),Z6634,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2608,Z3563⟩,⟨⟨(R u76 Z790 76),Z5576,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u4 Z1822 4),(R Z7148 u98 98),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2757,Z3805⟩⟩,⟨⟨⟨Z194,Z4510,Z194,Z194⟩,⟨(R u86 Z1123 86),(R Z5806 u107 107),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u112 Z2071 112),(R Z7592 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z387,(R Z5012 u107 107),Z387,Z387⟩,⟨(R u91 Z1385 91),Z6390,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2425 u45 45) u48 48),Z3372⟩,⟨⟨Z663,(R Z5330 u90 90),Z663,Z663⟩,⟨Z1654,Z6887,Z1654,Z1654⟩,Z2646,Z3616⟩,⟨⟨(R u1 Z827 1),(R (R Z5640 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,(R Z7240 u98 98),Z1850,Z1850⟩,(R u126 Z2815 126),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4079,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5699 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z7377,Z1924,Z1924⟩,(R Z2874 u120 120)⟩,⟨⟨(R u86 Z293 86),(R (R Z4699 u56 56) u120 120),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u71 Z1165 71),(R (R Z5872 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,(R Z7695 u28 28),Z2160,Z2160⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z462 u12 12),(R (R Z5078 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,Z6482,Z1485,Z1485⟩,(R u112 (R Z2504 u110 110) 112),Z3441⟩,⟨⟨(R u7 Z713 7),(R (R Z5384 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z6963 u98 98),Z1724,Z1724⟩,Z2675,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4186 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5724 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u7 Z1981 7),(R Z7461 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z6162,Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z7746 u28 28) u98 98),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z576 76),(R (R Z5129 u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1563,(R Z6563 u28 28),Z1563,Z1563⟩,(R u121 Z2550 121),Z3505⟩,⟨⟨(R u71 Z749 71),(R (R Z5529 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1792,(R Z7060 u98 98),Z1792,Z1792⟩,Z2719,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1103 86),(R (R Z5776 u56 56) u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u71 Z2019 71),(R Z7529 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4988 u56 56) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1368 91),Z6306,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u109 Z2339 109),(R Z7808 u98 98),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3324⟩,⟨⟨Z626,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z626,Z626⟩,⟨(R u91 Z1598 91),Z6650,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2613,Z3569⟩,⟨⟨Z798,(R (R Z5585 u56 56) u120 120),Z798,Z798⟩,⟨(R u4 Z1828 4),Z7155,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2766 u125 125),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4551,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1127 86),(R Z5812 u107 107),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2086 57),(R Z7596 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5018 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1391 91),Z6406,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u112 (R u109 Z2431 109) 112),Z3378⟩,⟨⟨Z679,(R Z5341 u90 90),Z679,Z679⟩,⟨Z1658,(R Z6891 u28 28),Z1658,Z1658⟩,Z2651,Z3633⟩,⟨⟨(R u65 Z847 65),(R (R Z5651 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7268 u98 98),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,Z2836,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4099,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R Z5706 u56 56) u120 120),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1937,(R Z7413 u28 28),Z1937,Z1937⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4722 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z6074,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7708 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z479 76),(R Z5104 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1496 u125 125),(R Z6502 u98 98),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2512 57),Z3447⟩,⟨⟨(R u7 Z720 7),(R (R Z5389 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z6984 u98 98),Z1734,Z1734⟩,Z2686,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4275 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),(R (R Z5744 u56 56) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1990 7),(R Z7466 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z328 71),(R Z4941 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),Z6186,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2279 112),(R Z7752 u28 28),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z584 76),(R (R Z5139 u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1580 91),Z6594,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2572,Z3521⟩,⟨⟨Z772,Z5541,Z772,Z772⟩,⟨(R Z1813 u107 107),(R Z7097 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2740,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1110 86),(R (R Z5783 u56 56) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z7566,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),Z5002,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1373 91),Z6342,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7823,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3333⟩,⟨⟨(R u109 Z635 109),(R Z5181 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6690,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2632,Z3594⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z5604,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1832,(R Z7180 u98 98),Z1832,Z1832⟩,(R Z2771 u125 125),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4587,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7609 u98 98),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3118⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6422,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R u112 Z2485 112),Z3385⟩,⟨⟨Z684,(R (R Z5354 u90 90) u107 107),Z684,Z684⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2657,Z3645⟩,⟨⟨(R u65 Z854 65),Z5666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z7274,Z1871,Z1871⟩,(R Z2848 u56 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),Z5713,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1954,Z7427,Z1954,Z1954⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4727 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1187,Z6102,Z1187,Z1187⟩,⟨Z2198,Z7714,Z2198,Z2198⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z5115 u84 84),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u126 Z1530 126),Z6522,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2530,Z3470⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,(R Z6999 u28 28),Z1770,Z1770⟩,Z2695,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1051 86),(R (R Z5751 u56 56) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u7 Z1996 7),Z7479,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z4951 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6206,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u76 Z2284 76),(R Z7764 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5148 u84 84) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u91 Z1585 91),(R Z6614 u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2582,Z3546⟩,⟨⟨(R Z782 u48 48),Z5550,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1817 u107 107),(R Z7135 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2745,Z3789⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z4502 u56 56) u120 120),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u86 Z1116 86),(R (R Z5787 u56 56) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u112 Z2058 112),(R Z7588 u28 28),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z368 71),Z5008,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1377 91),(R Z6370 u98 98),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2368 62),Z7830,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨Z652,(R (R (R Z5191 u56 56) u84 84) u120 120),Z652,Z652⟩,⟨Z1643,Z6710,Z1643,Z1643⟩,Z2642,Z3610⟩,⟨⟨(R u1 Z817 1),Z5616,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),Z7200,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u62 Z2789 62),Z3859⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1143 7),(R (R Z5861 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z7615,Z2141,Z2141⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z431 65),Z5046,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z6438,Z1464,Z1464⟩,(R u112 Z2489 112),Z3412⟩,⟨⟨Z695,(R (R Z5364 u90 90) u107 107),Z695,Z695⟩,⟨(R u65 Z1703 65),Z6899,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z3656⟩,⟨⟨Z866,Z5671,Z866,Z866⟩,⟨(R Z1897 u45 45),Z7289,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2863,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3903 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),Z5693,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u109 Z1911 109),Z7325,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2869⟩,⟨⟨(R u86 Z290 86),(R (R Z4684 u56 56) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1158 71),(R (R Z5869 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,(R Z7650 u28 28),Z2154,Z2154⟩,(R u62 Z3191 62)⟩,⟨⟨Z457,(R (R Z5054 u56 56) u120 120),Z457,Z457⟩,⟨Z1475,Z6458,Z1475,Z1475⟩,(R u112 (R Z2501 u110 110) 112),Z3427⟩,⟨⟨Z705,(R (R (R Z5379 u56 56) u90 90) u120 120),Z705,Z705⟩,⟨Z1717,(R Z6938 u98 98),Z1717,Z1717⟩,Z2669,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5721 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7449 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z320 71),(R Z4911 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u86 Z1210 86),(R Z6138 u98 98),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2245,(R (R Z7743 u28 28) u98 98),Z2245,Z2245⟩,Z3255⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5125 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z6546 u28 28),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,(R u121 Z2544 121),Z3500⟩,⟨⟨(R u71 Z745 71),Z5510,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u3 3),Z7020,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2716 u84 84),Z3749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4379,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R Z5759 u107 107),Z1064,Z1064⟩,⟨(R u71 Z2013 71),(R Z7514 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z337 7),Z4980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6294,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u109 Z2332 109),(R Z7798 u98 98),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3319⟩,⟨⟨Z599,(R (R Z5159 u84 84) u107 107),Z599,Z599⟩,⟨Z1594,Z6638,Z1594,Z1594⟩,(R Z2610 u98 98),Z3564⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R (R Z5578 u56 56) u120 120),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1824,(R Z7149 u98 98),Z1824,Z1824⟩,Z2758,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4515,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1124 86),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u112 Z2074 112),(R Z7593 u28 28),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u1 Z389 1),Z5015,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),Z6394,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2426 u48 48),Z3373⟩,⟨⟨Z665,(R Z5334 u90 90),Z665,Z665⟩,⟨Z1655,Z6888,Z1655,Z1655⟩,Z2647,Z3619⟩,⟨⟨(R u65 Z840 65),(R (R Z5644 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1852,(R (R Z7249 u28 28) u98 98),Z1852,Z1852⟩,(R u126 (R u86 Z2816 86) 126),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R Z5702 u56 56) u120 120),Z921,Z921⟩,⟨Z1925,Z7378,Z1925,Z1925⟩,(R Z2875 u120 120)⟩,⟨⟨Z295,(R (R Z4710 u56 56) u120 120),Z295,Z295⟩,⟨(R u71 Z1167 71),Z6030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z7698,Z2161,Z2161⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z467 76),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,Z6486,Z1487,Z1487⟩,(R u112 (R Z2506 u110 110) 112),Z3443⟩,⟨⟨(R u7 Z714 7),(R (R Z5385 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z6964,Z1726,Z1726⟩,Z2680,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4187 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5740 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u7 Z1984 7),(R Z7463 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z325 71),(R Z4920 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z6166,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u12 12),(R Z7749 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u76 Z578 76),(R Z5132 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1574 u27 27),(R Z6566 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2551 121),Z3506⟩,⟨⟨(R u71 Z751 71),Z5532,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1794,Z7061,Z1794,Z1794⟩,Z2723,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4410 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1104 86),Z5777,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u71 Z2021 71),(R Z7544 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4990,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1369 91),(R Z6310 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7812 u98 98),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3326⟩,⟨⟨(R u109 Z629 109),(R (R Z5163 u84 84) u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1603,Z6666,Z1603,Z1603⟩,Z2619,Z3570⟩,⟨⟨(R u112 Z799 112),(R (R Z5595 u56 56) u120 120),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1829,Z7156,Z1829,Z1829⟩,(R Z2767 u125 125),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4567,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1128 86),(R Z5813 u107 107),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7605 u98 98),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R Z6410 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u112 Z2435 112),Z3380⟩,⟨⟨Z680,(R (R Z5343 u90 90) u107 107),Z680,Z680⟩,⟨Z1659,Z6892,Z1659,Z1659⟩,Z2652,Z3635⟩,⟨⟨(R u65 Z849 65),(R (R Z5660 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z7269 u98 98),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,Z2839,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4110 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z5708 u107 107),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1949,(R Z7415 u98 98),Z1949,Z1949⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4723 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z6075,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7709 u98 98),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u76 Z481 76),(R Z5105 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1497 u125 125),Z6506,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2515 57),Z3449⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z6985,Z1735,Z1735⟩,(R Z2689 u56 56),Z3708⟩⟩,⟨⟨⟨Z35,(R (R Z4279 u90 90) u107 107),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z5747 u56 56) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1992 7),Z7469,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z329 71),(R Z4942 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z6190,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2280 112),(R Z7753 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u76 Z585 76),(R Z5142 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1581,(R Z6602 u98 98),Z1581,Z1581⟩,Z2576,Z3522⟩,⟨⟨(R Z779 u12 12),Z5545,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1814,Z7100,Z1814,Z1814⟩,Z2741,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4423,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1113 86),Z5784,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2052 u48 48),(R Z7568 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z362 71),(R Z5003 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1374 91),Z6350,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7827,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3337⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6694,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2634,Z3596⟩,⟨⟨(R u112 Z804 112),(R (R Z5605 u56 56) u120 120),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u4 Z1833 4),Z7181,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2772,Z3835⟩⟩,⟨⟨⟨Z247,(R Z4599 u107 107),Z247,Z247⟩,⟨(R u7 Z1137 7),Z5856,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7610 u98 98),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3119⟩,⟨⟨(R u65 Z427 65),(R Z5027 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),Z6426,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u112 Z2486 112),Z3386⟩,⟨⟨Z686,(R (R (R Z5360 u56 56) u90 90) u120 120),Z686,Z686⟩,⟨(R u65 Z1698 65),Z6896,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3647⟩,⟨⟨(R u65 Z856 65),Z5668,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),Z7275,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2850 u56 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5714 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z7436 u98 98),Z1966,Z1966⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4728 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1199,Z6110,Z1199,Z1199⟩,⟨Z2207,Z7715,Z2207,Z2207⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5116 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z6526,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,(R u121 Z2535 121),Z3471⟩,⟨⟨(R u71 Z736 71),(R Z5414 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z7009 u98 98),Z1773,Z1773⟩,Z2706,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1053 86),Z5752,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u7 Z1997 7),Z7490,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z333 71),Z4968,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z6218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2285 112),(R Z7769 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5151 u84 84),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 Z1586 91),(R Z6618 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2584,Z3547⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5553 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1818,Z7138,Z1818,Z1818⟩,Z2746,Z3799⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4503 u56 56) u120 120),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u86 Z1118 86),Z5788,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u112 Z2061 112),(R (R Z7589 u28 28) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z5009 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1378 91),Z6374,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2370 u45 45) u48 48),Z7832,(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,Z3355⟩,⟨⟨Z653,(R Z5192 u84 84),Z653,Z653⟩,⟨Z1649,Z6884,Z1649,Z1649⟩,Z2643,Z3611⟩,⟨⟨(R u1 Z819 1),(R Z5619 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),(R Z7217 u28 28),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u126 Z2803 126),Z3860⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z1145 7),(R (R Z5863 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,Z7623,Z2143,Z2143⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z436,Z5047,Z436,Z436⟩,⟨(R Z1469 u30 30),Z6442,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u112 Z2490 112),Z3413⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1704 65),Z6900,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,Z3661⟩,⟨⟨Z873,(R Z5674 u107 107),Z873,Z873⟩,⟨(R u109 Z1899 109),(R Z7299 u98 98),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2864,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28134 ok28134)
