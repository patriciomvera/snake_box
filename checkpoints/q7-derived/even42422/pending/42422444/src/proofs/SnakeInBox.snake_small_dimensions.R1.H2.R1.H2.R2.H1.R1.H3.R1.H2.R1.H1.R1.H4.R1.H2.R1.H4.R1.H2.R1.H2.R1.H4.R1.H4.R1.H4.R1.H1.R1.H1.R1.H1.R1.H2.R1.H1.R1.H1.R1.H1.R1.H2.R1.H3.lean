import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 936845485422542896) (lf 57349)) (node (lf 53330676293661) (lf 119856968712216) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 981890277923356726) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 127555697967208) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 85770967089180) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 109961632350236) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162635) (lf 1035930177333149754) (lf 59928820162635) (lf 59928820162635)) (node (lf 958517) (lf 936825693675978764) (lf 958517) (lf 958517))) (node (node (lf 5570224147) (lf 119852807667723) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681310224) (lf 13690830888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322190992) (lf 9150593983432754987092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 7674638249566820237332) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 16644104312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 112155286749236) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066907) (lf 82472499150870) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473719) (lf 90165859352608) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597573) (lf 3424627) (lf 114361558040656) (lf 1597573)) (node (lf 6644097059) (lf 85770363011100) (lf 6644097059) (lf 6644097059)) (node (lf 13893165251) (lf 112158642372662) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365787996326) (lf 999907978054975558) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552835717) (lf 10470121500) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292772) (lf 8486511165991677591580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956300009) (lf 936849886958714892) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29139004497941) (lf 1116994971229945914) (lf 29139004497941) (lf 29139004497941)) (node (lf 102266595197074) (lf 1032232) (lf 102266595197074) (lf 102266595197074)) (node (lf 14698569923) (lf 1035951068054077536) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7674755343157132083220) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 9150287705672744402968) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 900825483422728244) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 891797397742075930) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 936853181466918944) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 936856480538820676) (lf 2483200005)) (node (lf 11611185285) (lf 837755296490635292) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098593321028) (lf 16643981366) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1949898) (lf 6124985642184786214924) (lf 1949898) (lf 1949898))) (node (node (lf 1187975) (lf 94561624227851) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 94566456066088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 112163608428616) (lf 7449731143) (lf 7449731143)) (node (lf 2097340) (lf 7305586274501646270484) (lf 2097340) (lf 2097340))) (node (node (lf 954848893111279762) (lf 918844280247222279) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16644571321) (lf 102266124582956) (lf 16644571321) (lf 16644571321)) (node (lf 14161600663) (lf 101166210785318) (lf 14161600663) (lf 14161600663)) (node (lf 3162407) (lf 7674638250666331865110) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 10200973336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 112158642372660) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321375) (lf 855774098281185316) (lf 15101321375) (lf 15101321375)) (node (lf 3293515) (lf 936849888569327652) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 83572212269080) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 8486340029205837201436) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 8265060181606887161914) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 675616915825278988) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 123151745187847) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1008908577555300392) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 119860458373196) (lf 53331750363153) (lf 53331750363153)) (node (lf 3318163) (lf 6272631656766815633428) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 1117009264881107028) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221098) (lf 8486457131592242069548) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865689) (lf 675621317093015572) (lf 66526426865689) (lf 66526426865689)) (node (lf 3506477) (lf 738675007189975066) (lf 3506477) (lf 3506477))) (node (node (lf 6375858207) (lf 7822284261949826400280) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 16643981364) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 101166479376426) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178841) (lf 7674701309857208188966) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 891817192172601406) (lf 286727)) (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7822338331541218279556) (lf 1116998268757737526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 104462732165182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 85770967105564) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 112160655638556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688525) (lf 7822320312737077985344) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 442379) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 1008922871206674472) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 136353669906516) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 101165002588180) (lf 3227925) (lf 3227925))) (node (node (lf 102815008792731) (lf 1032203) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672815) (lf 442420) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244826) (lf 101165137199126) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440955) (lf 91265370996768) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3424633) (lf 127555697705048) (lf 1597575)) (node (lf 11476983971) (lf 774704906270769180) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 14227767350) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1044946173352017994) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 102258474024971) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 126454307012636) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362968260748) (lf 9150566950839874437184) (lf 114362968260748) (lf 114362968260748)) (node (lf 140754200477928) (lf 7674701295563557027852) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 46732801122309) (lf 918839882200645643) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363716796102272647188) (lf 11543150636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 136354877866086) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391773) (lf 8781587009179482718228) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 918817891967893528) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 1008911876090232884) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 90169080578080) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260741) (lf 936856480001851424) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8781695128555888640080) (lf 10000343173)) (node (lf 30239724216359) (lf 954848888547098652) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 7527136375461634375738) (lf 128107132035271) (lf 128107132035271)) (node (lf 15973564586) (lf 7010429357724455305228) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 123151745187880) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 119860189937736) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902398014) (lf 7010456383720266088468) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 13422878792) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 9150449846254446313516) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577519767) (lf 666609719791747084) (lf 16577519767) (lf 16577519767)) (node (lf 3309863) (lf 1044936278686892054) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 864774695634255896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 14227767348) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 90169081004068) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 828755801064947750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 900803497418096664) (lf 1630343) (lf 1630343)) (node (lf 1333122667058085924) (lf 7379562406379015110684) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 120410416455883) (lf 8265096210403906191418) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 425995) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 954868679756480552) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 9150593979034708475980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 14630469643) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 8265123224305089069100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426767385) (lf 747678911131074580) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260721) (lf 765696604954247194) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918762827780) (lf 900822184887795766) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140752589668560) (lf 882802293115224112) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359067) (lf 8560226090190170095654) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 936856486981271620) (lf 286739)) (node (lf 87046201075363972919787536) (lf 864776894657396764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 1008916274136809526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 936856483760046148) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 8265096193911231774748) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162573) (lf 900825487046672448) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712130791) (lf 828755799320117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 8456159243) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1008926169741606952) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 9150593986731289870426) (lf 6107586579) (lf 6107586579)) (node (lf 3211543) (lf 855765298966937620) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 6346382606463792283672) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 900822184887795764) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321755) (lf 82472499609622) (lf 6510321755) (lf 6510321755)) (node (lf 3277119) (lf 882802288551657504) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3539321) (lf 7674728344649111994430) (lf 1335443)) (node (lf 1351717) (lf 900805692213329948) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 14630469686) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 1071971069651173456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385035) (lf 123151745089547) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 1116978477951549468) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 1008911878103760960) (lf 5436465227) (lf 5436465227)) (node (lf 1040507) (lf 7674737324360576057356) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235091) (lf 981890277923356683) (lf 117108257235091) (lf 117108257235091)) (node (lf 65425170161687) (lf 864785690750533676) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400518164) (lf 666609718516678668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178785) (lf 693636811892932630) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521677) (lf 7822194189957278826520) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744825) (lf 954873077803057204) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 107761266884640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 111056580591648) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 83571943604235) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 1116978477548355612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 8486367067296275890234) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 7674512144379207122956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 9060139060) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 105557411676200) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 126457259802696) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 738671705165398036) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 109960223506504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 109962706092076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135254024700054) (lf 738667313829806092) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162411) (lf 891795195497594902) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 10200989720) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 14630469684) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 101166210940966) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7379382255801213173892) (lf 981868287690473479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841543503907) (lf 8265006121918684200988) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698520779) (lf 8265123232001670463546) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 693631314334793740) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 8456142859) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 918844280247222312) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573321) (lf 13691240524) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244301) (lf 7231871355800711905300) (lf 3244301) (lf 3244301))) (node (node (lf 828746454143238280) (lf 15033171979) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 1008900882987483180) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 882786899952435220) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 101165405241370) (lf 3391797) (lf 3391797))) (node (node (lf 18144022470681) (lf 8486421091800106762264) (lf 18144022470681) (lf 18144022470681)) (node (lf 13758931139) (lf 1008908577555300406) (lf 13758931139) (lf 13758931139)) (node (lf 15637979301) (lf 1044931879700856880) (lf 15637979301) (lf 15637979301)) (node (lf 3539291) (lf 855785096081817648) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 108863999901766) (lf 1106053)) (node (lf 2885984291) (lf 981870486713860124) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 954875276826345526) (lf 13490512067) (lf 13490512067)) (node (lf 128108608413863) (lf 1071964472581406788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 981870486713761799) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 8265123215508996046876) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 918839885556187200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13872496543863466164312) (lf 7305703363693911605260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15944596496403) (lf 981886979388424203) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557187603) (lf 15033172008) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 7674728321559367811092) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 7822122132363240767512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935583390) (lf 1008908577555300404) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321749) (lf 792718205939744794) (lf 6510321749) (lf 6510321749)) (node (lf 3440961) (lf 104465953177632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3391869) (lf 936853182003937342) (lf 1089541)) (node (lf 29139809902597) (lf 1008892084880834588) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874309) (lf 1117015860944044086) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 5534689831825006821388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 1138728) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 1008900880973791272) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 12885934144) (lf 5302214727) (lf 5302214727)) (node (lf 1007709) (lf 5682272796012252938260) (lf 1007709) (lf 1007709))) (node (node (lf 117108257235077) (lf 12885426187) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 11543167020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112082825364) (lf 1044912087619141644) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293473) (lf 7674584207470803320854) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875768844) (lf 837753097467363352) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118384) (lf 954875276826345524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 127552476479520) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 7674593222366639472676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 702645113813434392) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 7527109337371195686940) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044945627757707400) (lf 109963645616186) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584176538181550126) (lf 8781316788803793485836) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 109960223064116) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8456159272) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8265096220299510841420) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 891794094777696276) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 1035944471588290644) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 112161729380396) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 882782501905924108) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 855768595756744730) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 7822257240352062128152) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 15033172020) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 936839991085629478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391829) (lf 101166210547750) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 10201653272) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 864776898818342940) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698504387) (lf 123157785346106) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 101164465258508) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 109960223064118) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 1117002666804314152) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 9150566961834990714964) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162383) (lf 6494019607249497178132) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 15436144742) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1116987274044571692) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 81372987981844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522869) (lf 909811793030365210) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 116558433779736) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342661) (lf 102263037575222) (lf 112713432342661) (lf 112713432342661)) (node (lf 1605796) (lf 111063023550538) (lf 1605796) (lf 1605796)) (node (lf 3318163) (lf 1044936280431722544) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1044931877553242160) (lf 155653)) (node (lf 35736342700049) (lf 123155503644696) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289221) (lf 1008911876090232886) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 882809989696618558) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 85765396856843) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 900805695837372444) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 136351925076026) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 76971719786508) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 123151745204235) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1117004865827602472) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 1008922873220038740) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326223) (lf 792714904183635988) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 16643981323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 116553870131252) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 738672811387944982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522871) (lf 101166210138144) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3252619) (lf 999913478834339920) (lf 1138823)) (node (lf 11208532131) (lf 7379472334386467536924) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 981901273039798326) (lf 15503777987) (lf 15503777987)) (node (lf 1071984270166769830) (lf 1044943974328762438) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552966797) (lf 1116978478555529244) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 123155772080156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 954868682575216704) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956299961) (lf 101164465717260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46731190542357) (lf 102263642112058) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 136347898544168) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 909808494495481876) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 702645113209454616) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 918839882200645684) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 936833394015862810) (lf 6241755165) (lf 6241755165)) (node (lf 3178821) (lf 104459510726688) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 94569074278532) (lf 864776894657511452) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 1032246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1949866) (lf 6272559594774731063308) (lf 1949866) (lf 1949866))) (node (node (lf 1302673) (lf 837764092583575563) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 3624304680) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 8265096218100487585864) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 7674521155976508391444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 954873077803057159) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261784) (lf 9150422824656682041388) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577716423) (lf 101166210834470) (lf 16577716423) (lf 16577716423)) (node (lf 3211559) (lf 792716003695263766) (lf 3211559) (lf 3211559))) (node (node (lf 86321998758028) (lf 1116976278525083672) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 981901273039798324) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 891802895300214820) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 101166076330020) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 83571943850008) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 102265050841116) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175202411205714526218) (lf 112162668904506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007735) (lf 6272586616372495335436) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 123151745187851) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 12482723880) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 9150566957436944203852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454868) (lf 116557293273172) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855787295844221082) (lf 116559775957036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 693635715602530324) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 828753601236353050) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 1032244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668560) (lf 93467615887402) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211609) (lf 7674737338654227218470) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 936853188446388286) (lf 155659)) (node (lf 87046200935750735069642768) (lf 85765396955164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 105561572507702) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1044939576282251326) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 85765531074571) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9150503880653881835548) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8265042170506912530496) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523800679) (lf 7453232280287582666764) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1138742) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 1035944469373550632) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933443) (lf 14228111444) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 1044936278552674324) (lf 3277077) (lf 3277077))) (node (node (lf 120407194837147) (lf 1138814) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 136347495350324) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489179290) (lf 882787999464062998) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506491) (lf 101166478606368) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3449251) (lf 130854232637528) (lf 1204363)) (node (lf 12013854883) (lf 85765531271196) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1117009263874179126) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 114358336815184) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980775231620) (lf 109960223064104) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 1035913684658733084) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 981890280339488832) (lf 112713499443340) (lf 112713499443340)) (node (lf 140754200477880) (lf 855760900920426508) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83417800140907063963435012) (lf 954868679756480519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387172460461588500) (lf 1116987273641361452) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726248130400632900) (lf 15436071014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3440925) (lf 999880487445659668) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069845) (lf 1008889885857480728) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691421881) (lf 12885426228) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701903) (lf 91268592222240) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342661) (lf 107758045659168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 981870486713974812) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614601) (lf 7822284280641524072506) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 11543085063) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 426024) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 981894678385999944) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544365527102) (lf 7231817312605183361044) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84022336846697872777953286) (lf 13422362635) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 864785694911365164) (lf 1531963) (lf 1531963)) (node (lf 135254830104774) (lf 675616919046504460) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326247) (lf 7305793441184017317910) (lf 3326247) (lf 3326247))) (node (node (lf 103364630315148) (lf 918817891968008216) (lf 103364630315148) (lf 103364630315148)) (node (lf 6644359235) (lf 1117009263874179124) (lf 6644359235) (lf 6644359235)) (node (lf 53332690051161) (lf 1044925282631090212) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 84122371432581) (lf 918817895927611416) (lf 84122371432581) (lf 84122371432581)) (node (lf 1333122667527872550) (lf 7527136358968959959068) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 13893214411) (lf 116560715481146) (lf 13893214411) (lf 13893214411)) (node (lf 1007699) (lf 7305604284502109274124) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 1138740) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632368042000) (lf 1008918475173527628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3383707) (lf 738671708655091732) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 14630871130) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 119858310889516) (lf 12953559227) (lf 12953559227)) (node (lf 12691792317210304249880) (lf 792714907404861460) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309873) (lf 792718202718519322) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 8265042148516679974936) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 918836583665713206) (lf 117111478853827) (lf 117111478853827)) (node (lf 17181712592) (lf 891809492369981488) (lf 17181712592) (lf 17181712592)) (node (lf 3391835) (lf 8781587019075087368230) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 107764488273988) (lf 548883)) (node (lf 87046201075363972785569808) (lf 900805692213231644) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12027736542807803314182) (lf 13422362678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 107761267048516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 954848888546885639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 2040055) (lf 7010528436916257636364) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1035947767908483112) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 1008926171754922074) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 8191210134026410508308) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 702645108377616408) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 918836583665713204) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869909) (lf 1044917586049695766) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 891809487940616224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3187075) (lf 882809986475393086) (lf 1597587)) (node (lf 29139809902627) (lf 918820090991247388) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874311) (lf 1117012562409111606) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059530792) (lf 122054918258776) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 647179) (lf 327687) (lf 647179) (lf 647179)) (node (lf 103915728511141) (lf 94561490010152) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 891789697939456012) (lf 1007707) (lf 1007707))) (node (node (lf 117108525670547) (lf 1008911876090232839) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 900814488306368556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 117112149942421) (lf 666609718919331852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 891795194289324054) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875818004) (lf 8043555118842196099096) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744817) (lf 1008916274136809524) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424664121374) (lf 108860778528800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 114355115524128) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 85771235328007) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 85770363125788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 105565599039546) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 666609716570521612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 3624304651) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 119852807667752) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 136352864600136) (lf 14966972615) (lf 14966972615)) (node (lf 141303889002688) (lf 101165002129428) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10268893331) (lf 13691314252) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 9150485875051465343020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135254830006422) (lf 747674513084563468) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195179) (lf 936831191771381782) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 83571339870232) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1117012562409111604) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 855775197792813094) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293521) (lf 891813892429758502) (lf 3293521) (lf 3293521)))) (node (node (node (lf 900799099506311300) (lf 1008889885857349639) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 8486367050803601473564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 119859250413626) (lf 120410416439491) (lf 120410416439491)) (node (lf 111830139851395718072385586) (lf 8191048000041778364428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940553) (lf 102263641554998) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622121) (lf 1008916274136809512) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556937) (lf 1117004866230616140) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260685) (lf 7305658332095684329492) (lf 3260685) (lf 3260685))) (node (node (lf 101165338640520) (lf 1117015861950873696) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559197) (lf 126455380754476) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905947) (lf 891794099207192596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424565) (lf 1044936278955327514) (lf 3424565) (lf 3424565))) (node (node (lf 35736342749213) (lf 918817895323631640) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295802051) (lf 1035930175722176566) (lf 14295802051) (lf 14295802051)) (node (lf 1900740) (lf 104465953783870) (lf 1900740) (lf 1900740)) (node (lf 3162463) (lf 936849889374634032) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1044943977549987910) (lf 1138821)) (node (lf 6644080675) (lf 1008892084880736284) (lf 6644080675) (lf 6644080675)) (node (lf 13893181639) (lf 981896874993221686) (lf 13893181639) (lf 13893181639)) (node (lf 135805726941383) (lf 909835985507401798) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 981870486713761803) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 119857237147676) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 8043735284817523802176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1693419988264583272) (lf 7674638245168773726220) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 1035930177937129530) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 123153758814248) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 14630764634) (lf 1794259) (lf 1794259)) (node (lf 3522841) (lf 882786896731209748) (lf 3522841) (lf 3522841))) (node (node (lf 8043618172539944263818) (lf 8264843990133075312664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 12482723892) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321741) (lf 101165405634586) (lf 6510321741) (lf 6510321741)) (node (lf 3473729) (lf 114361557975072) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8191291221909447508030) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 10469408796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745221) (lf 123153758814262) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016073) (lf 5682263784414951669772) (lf 16712016073) (lf 16712016073))) (node (node (lf 647215) (lf 136348502523944) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 1035922479140667432) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 1116998269160849472) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 675621310113693716) (lf 893021) (lf 893021))) (node (node (lf 117108525670533) (lf 12886040640) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 94566456148012) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295793812) (lf 12349038624) (lf 14295793812) (lf 14295793812)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 864774695634239512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 1008918473160097844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025195727) (lf 747687707224096804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162443) (lf 747687704002871332) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 1105927) (lf 1105927)) (node (lf 126455515504774) (lf 7822257242551085383708) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044949476249747592) (lf 900822188511789114) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911055) (lf 6493929530858903093260) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 116557292929076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 864793387331960872) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 116561923440716) (lf 44535523156041) (lf 44535523156041)) (node (lf 3252619) (lf 936830091722489876) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 14227767303) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 918828890439909420) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 891789701160681484) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326251) (lf 882790193923620890) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (node (lf 945866985711370435) (lf 1117015860944044084) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 12986944728738600517664) (lf 91268592631846) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 7527172387765978988572) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 9150593969139103825978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16510501042) (lf 855760899175350284) (lf 16510501042) (lf 16510501042))) (node (node (lf 1543675923) (lf 116557292929078) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 109959619084328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322191048) (lf 981901275455766612) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211535) (lf 7010528441314304147476) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 15435874315) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 102258474139700) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357895706) (lf 999880490264281108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359031) (lf 936833390794637338) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 9150539907251877609496) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295834821) (lf 900825483422728246) (lf 14295834821) (lf 14295834821)) (node (lf 15570862244) (lf 114361558433872) (lf 15570862244) (lf 15570862244)) (node (lf 3342687) (lf 7674728336952530599984) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 1071953475720118320) (lf 548869)) (node (lf 53330676293657) (lf 9150593950447406153752) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 1035933474257109046) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 891817188951375934) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 85771235524636) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 7822338307344378200092) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710789) (lf 12483280954) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523817079) (lf 7305649320498383061004) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 126452897726518) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 112158642372648) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 126458065109076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 119852807667764) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 747680010642702358) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359035) (lf 891803990382395424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3375481) (lf 1044949475108126800) (lf 1204359)) (node (lf 11476967587) (lf 8264916049926136627228) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 1008922871206674486) (lf 15503843527) (lf 15503843527)) (node (lf 1108013067185733798) (lf 936859782294929482) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 6346382602072256233604) (lf 85770967695388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 9150593952646429409308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114362968260804) (lf 8265123235300205346880) (lf 114362968260804) (lf 114362968260804)) (node (lf 136905775456441) (lf 1044936278015803404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801155093) (lf 102263037575179) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461703204) (lf 94561624293420) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1744981) (lf 15033417824) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 936830092259754004) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 83566507917336) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 954868679756480564) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 84671522865178) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 999903577189629984) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 8781587036667273412678) (lf 4630814725)) (node (lf 1368103) (lf 900805692213346332) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 136347898544182) (lf 128106595147973) (lf 128106595147973)) (node (lf 15973564586) (lf 6493920523659648335884) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 112155286732840) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 116561655005256) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529118) (lf 675621313871790100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954848892909928580) (lf 1008916274136809479) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513944) (lf 837764097147093036) (lf 16644513944) (lf 16644513944)) (node (lf 14966907031) (lf 12349038680) (lf 14966907031) (lf 14966907031)) (node (lf 3227943) (lf 936849887629803542) (lf 3227943) (lf 3227943))) (node (node (lf 103364630364308) (lf 83571339853848) (lf 103364630364308) (lf 103364630364308)) (node (lf 4765294659) (lf 1008922871206674484) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 909817293809729572) (lf 14967070879) (lf 14967070879)) (node (lf 3391821) (lf 1044936279626416164) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 864774695634010119) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 9150422815860589019164) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175256455500754599946) (lf 918836587021303866) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 425991) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1116994970222805032) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 981896877409255500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 7010501419716539875348) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 116556688949259) (lf 84122774184073) (lf 84122774184073)) (node (lf 855787295844155546) (lf 9150539918246993887276) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287234073) (lf 81372987523092) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 747682206444732442) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 9150449835259330035736) (lf 12819095707) (lf 12819095707)) (node (lf 11953832472922519257092) (lf 136347898544180) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101313232) (lf 101166882029616) (lf 15101313232) (lf 15101313232)) (node (lf 3227993) (lf 891803991590617126) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3178861) (lf 104465953390654) (lf 286731)) (node (lf 87046201075363972919820312) (lf 85765531172892) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 56630151028807) (lf 954873077803057206) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 891820487486259268) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 42334217805837) (lf 837755296490422279) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 918820094346887196) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 109964048269376) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800631) (lf 7674593209172499939340) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 136348502523958) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 14227767336) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 1117009264277127252) (lf 5704933395) (lf 5704933395)) (node (lf 3326229) (lf 7231979442191768993812) (lf 3326229) (lf 3326229))) (node (node (lf 102814874558611) (lf 136348502573176) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 8456159284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410617757850) (lf 891795198718820374) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522875) (lf 93464394285088) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1044957171689521246) (lf 1335435)) (node (lf 12013887651) (lf 837755296490618908) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 116556688949302) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 999913475613114448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 116557292929064) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 136349911810076) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362968211596) (lf 123158187999296) (lf 114362968211596) (lf 114362968211596)) (node (lf 136905708339384) (lf 7674728317161321299980) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 83418980732527781374738436) (lf 954868683179196480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 94566456131628) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974726248130400632852) (lf 16644030584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3490077) (lf 1044916484390453268) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 10200875032) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 1116998268757737524) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701855) (lf 96766150443040) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162439) (lf 936857579513495584) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1008892084880850972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 8043645209526441345082) (lf 128106595147913) (lf 128106595147913)) (node (lf 200118431744044) (lf 7305577262904345001996) (lf 200118431744044) (lf 200118431744044))) (node (node (lf 1695883) (lf 11543085067) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 136347495333928) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 123158724870216) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 7305604288900155785236) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256524826167014998022) (lf 13422911560) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 7822320301741961707564) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885166742) (lf 693631317556019212) (lf 122059885166742) (lf 122059885166742)) (node (lf 3424553) (lf 7674728322658879438870) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 981868287690719256) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 116556688949300) (lf 6644392003) (lf 6644392003)) (node (lf 53332690051105) (lf 1071946880395362340) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211601) (lf 792724799788285990) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110511187435657) (lf 954846692946640920) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333122667527872548) (lf 7822284264148849655836) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 120410282221763) (lf 9150539925943575281722) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 7453178237092054122508) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 136348502523956) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 12885426216) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 126457528238156) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 6494001592850987663380) (lf 3178765) (lf 3178765))) (node (node (lf 84122707067016) (lf 119855223881739) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685107373) (lf 123156845821996) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449987481624) (lf 101165002981396) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326257) (lf 855785094605422618) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (node (lf 13490495683) (lf 954865381221548086) (lf 13490495683) (lf 13490495683)) (node (lf 6913024067) (lf 936845488643768368) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 1044936280029069354) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 1044942878038360132) (lf 548899)) (node (lf 1335331) (lf 918820090991149084) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 1117002666804314166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805324288199) (lf 999906878543347780) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136398098442) (lf 954848891969896476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964965) (lf 9150539909450900865052) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 8043699256020504772672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023655) (lf 7453250294686092181516) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 900822189115768890) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 14630469672) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 126458467762266) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 6862891440528599253016) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 954865381221548084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241869901) (lf 84671522406426) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 936845484885409824) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3219847) (lf 7674737351848366751806) (lf 1597603)) (node (lf 29140078338083) (lf 954848888547082268) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745223) (lf 119855223881782) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016103) (lf 127552476479576) (lf 16712016103) (lf 16712016103))) (node (node (lf 647175) (lf 1105960) (lf 647175) (lf 647175)) (node (lf 97318390243469) (lf 900814488306286632) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1035933475868033088) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 936825694213242892) (lf 1007675) (lf 1007675))) (node (node (lf 86321931657349) (lf 1008911876090232843) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578662) (lf 981879282806997036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295908548) (lf 747674512212148236) (lf 14295908548) (lf 14295908548)) (node (lf 3244321) (lf 82469277925398) (lf 3244321) (lf 3244321))) (node (node (lf 10478164982626875817996) (lf 8264916047727113371672) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557171377) (lf 13422362676) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357932668928030) (lf 114358336749600) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293511) (lf 127550328864800) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 105562176487435) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 7084387479601361141788) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107132035209) (lf 9150449853951027707962) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648378493358686254) (lf 8191020978444014092300) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433759) (lf 102263641554996) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 126450682740776) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 13422805064) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 855765297221861396) (lf 3187075) (lf 3187075))) (node (node (lf 10671562903) (lf 13690830859) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 7822338316140471222316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108007568218308758) (lf 792710509358350348) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244331) (lf 1044917583902081046) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 7084387477402337886232) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 119855223881780) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 882796795557085222) (lf 53332555800609) (lf 53332555800609)) (node (lf 3342673) (lf 909828290939273254) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900803497552822404) (lf 1008889888475185176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994466657705893576714) (lf 105563585773596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 9150566947541339553850) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 102258474139659) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605737) (lf 1035937872303685672) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 8265123246295321624660) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 7674593213570546450452) (lf 3293453) (lf 3293453))) (node (node (lf 101165338624136) (lf 123154363039840) (lf 101165338624136) (lf 101165338624136)) (node (lf 12684992669) (lf 136350985551916) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 909808497716707348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 855768597501820954) (lf 3473717) (lf 3473717))) (node (node (lf 35736342749209) (lf 8043735262827291246616) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747322053) (lf 12482723894) (lf 117111747322053) (lf 117111747322053)) (node (lf 1900708) (lf 107764488667204) (lf 1900708) (lf 1900708)) (node (lf 3211615) (lf 101166881636400) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 936859785516154954) (lf 1204357)) (node (lf 2886000675) (lf 10469310492) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1008918473160097846) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 936857583271673926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 1008892084880637959) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 9150566931048665137180) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 8265096213702441074752) (lf 114912724082885) (lf 114912724082885)) (node (lf 1693419988264583256) (lf 792710506137124876) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190509587) (lf 12482723847) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 15435874344) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1117012562812010586) (lf 1728707) (lf 1728707)) (node (lf 3162395) (lf 7674737328758622568468) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 8486204919017992585240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935485086) (lf 1116994970222805044) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321693) (lf 855768600723046426) (lf 6510321693) (lf 6510321693)) (node (lf 3506497) (lf 12348751904) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 999903577189843006) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 1116978477548339228) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333810761) (lf 15435874358) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 666609712812425228) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 9060728872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 11543085096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8043699260418551283784) (lf 7449731147) (lf 7449731147)) (node (lf 1711434936395595868) (lf 6051207677487115059220) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 702645114753925252) (lf 1116998269764829248) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184537) (lf 7084387488397454164012) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967005383) (lf 104461456883744) (lf 14967005383) (lf 14967005383)) (node (lf 3195173) (lf 7231916392896497319958) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186389) (lf 954846689523826712) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151792) (lf 13690830900) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025195679) (lf 792723703497883684) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195211) (lf 7674638258362913259556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 774702707851493400) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 8043618171436002656284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 7822338323837052616762) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 7305586270103599759372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 116557561364532) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 954865381221548072) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 9150539935839179931724) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 81369766297620) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 14228185172) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 76974941470732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440941) (lf 891797393312579610) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 837753102030815256) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 123153758814260) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 1044926382142717990) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490133) (lf 1044936279760633894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 83571944439832) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 8043681221830785957916) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1008908579568877626) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 882782497342226444) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 116553870131211) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 954875276826345512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 8486511196778003169364) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 105557411676212) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 1044916486538067988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408183) (lf 891802890870751264) (lf 3408183) (lf 3408183))) (node (node (lf 35736342732817) (lf 8265123213309972791320) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111478853765) (lf 918839882200645686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 12349145176) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 882802289893998640) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 882809992917844030) (lf 155655)) (node (lf 53330676293649) (lf 1008889887871205400) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295801989) (lf 12885426230) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 936853185225162814) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 85765531074567) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 8265060165114212745244) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1116994970625966138) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 738667310608580620) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1105974) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 981901273039798312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1035944470984310868) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 891813891221798932) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 1106046) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 123151745204276) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489244874) (lf 792716006916489238) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391803) (lf 936839987327189024) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3408249) (lf 1071971072872398928) (lf 1335431)) (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1035944469373550646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 111059801931850) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7526974222789667537028) (lf 85770362912779) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1008892086894460956) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 119859653066816) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956185273) (lf 7453340366678639755276) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 900825483422728199) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 837764092583641132) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133264076821) (lf 1117015861346893920) (lf 51133264076821) (lf 51133264076821)) (node (lf 3375389) (lf 8560226080294565445652) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521691) (lf 864774695634141208) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926223028256) (lf 981890277923356724) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 1044919785072951322) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227973) (lf 891820483057057824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1044949469739286608) (lf 9463472261)) (node (lf 30239321546787) (lf 918820090991263772) (lf 30239321546787) (lf 30239321546787)) (node (lf 110514274869385) (lf 7379562422871689527354) (lf 110514274869385) (lf 110514274869385)) (node (lf 1654954) (lf 828743704692031500) (lf 1654954) (lf 1654954))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 119852807651368) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 954873080621727816) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 828747003763834900) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954848893111279748) (lf 13422362631) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 136352328261784) (lf 105564659515436) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577716375) (lf 114357464399952) (lf 16577716375) (lf 16577716375)) (node (lf 3260711) (lf 101165136805910) (lf 3260711) (lf 3260711))) (node (node (lf 103364630364300) (lf 837753097467379736) (lf 103364630364300) (lf 103364630364300)) (node (lf 5033730115) (lf 1035944469373550644) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 936838891574001700) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457357) (lf 936838888352776228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331929636) (lf 837755301054070812) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 113813212455107) (lf 8043735281518988918842) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 1105972) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 102263037575208) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 123158993305676) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 1008926169741606919) (lf 101715094462613) (lf 101715094462613)) (node (lf 846779546229620890) (lf 954857687458938924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 738671711876317204) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 828755800259641370) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 864774699795087384) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 864793387331960886) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17181712606) (lf 855780695350951984) (lf 17181712606) (lf 17181712606)) (node (lf 3342681) (lf 936839987864404006) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3195245) (lf 1044939579503476798) (lf 548875)) (node (lf 87046201075363972919820304) (lf 837755296490520604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027628456416746422278) (lf 981894675969933366) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726957799) (lf 909834885995774020) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 837755296490422283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8043735265026314502172) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9150485886046581620800) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 747674509863337996) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 9060728886) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 116556688949288) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586627) (lf 123159932829786) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 702645107438092312) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 864793387331960884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 936831194992607254) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244351) (lf 101166881308704) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3506553) (lf 7305793463174249873470) (lf 1597579)) (node (lf 801734203301724323) (lf 864776894657495068) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729259987013) (lf 1008926169741606966) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 1044949471886901328) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647185) (lf 119852807553035) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 10470015004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 140754200363192) (lf 882782498684698636) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 86321931657363) (lf 954868679756480523) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 837764092583657516) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 12349145211) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3522845) (lf 8781695095570539806740) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521685) (lf 83571339755544) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389105) (lf 105561572507700) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 12349145120) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211591) (lf 108857557303328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 10469425180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 8265006138411358617658) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 94566456066059) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 102258474139688) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1008916276150272072) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 693635712381304852) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856673923078) (lf 1117002667811340360) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957909034) (lf 8265042159511796252716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135254830104726) (lf 76974941011980) (lf 135254830104726) (lf 135254830104726)) (node (lf 3457321) (lf 7674737329858134196246) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 1008889885857595416) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1008926169741606964) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 792724803009511462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 684626317392527492) (lf 954846693215076376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 8043645193033766928412) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 954865384040333370) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 7674539165976971395084) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 9060728884) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 105561572507688) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 136353133035596) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 101165338640532) (lf 15033491552) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685107357) (lf 9150593961442522431532) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449987383320) (lf 855765302188163092) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3375413) (lf 936849887898239002) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459926) (lf 8265060162915189489688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 981886979388424246) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 96766150770736) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 936842186887659562) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 936857586492899398) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 109959619084342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 1044942874817134660) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 954848891365916700) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2039929) (lf 765688908372852748) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 954865384644313146) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 119855223881768) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1035947769519194202) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 7526974227183351070744) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 981886979388424244) (lf 105565935583406) (lf 105565935583406)) (node (lf 6241869853) (lf 738675010411200538) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 96762929217568) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 891817185730150462) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 981870486713958428) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 15033172022) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1044957168468295774) (lf 15638257865) (lf 15638257865))) (node (node (lf 385055) (lf 327691) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 954857684640038952) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 136352327729216) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 1044912086343942156) (lf 1007725) (lf 1007725))) (node (node (lf 117108525703317) (lf 12886007872) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 1008900880973873196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295908500) (lf 936825696159399948) (lf 14295908500) (lf 14295908500)) (node (lf 3277089) (lf 7305649325995941199894) (lf 3277089) (lf 3277089))) (node (node (lf 10478164980977407000588) (lf 9150359763266782461976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 1117002666804314164) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357382577569822) (lf 9127526432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 1105931) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 7379535384781250838556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 864793391492759610) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648386740299874350) (lf 8559955859918876213260) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695903) (lf 105557411659787) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 442408) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1117002667207360584) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 882786895388737556) (lf 3195139) (lf 3195139))) (node (node (lf 711652314142883974) (lf 1008922873824018516) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 101164466110476) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260715) (lf 101165404782618) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 7527109335172172431384) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1035951066443415604) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 891803994811842598) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 936849888703545382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900803498022609030) (lf 1035911486239457304) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994520702000933650442) (lf 9150449837458353291292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 981886981804605498) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 792710503452639244) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248239752) (lf 105557411676171) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605713) (lf 13422362664) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 119860995244116) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326221) (lf 747678907909849108) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 123153758814219) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 11543756844) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825608357357961290) (lf 936830095480979476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3506485) (lf 891797394520850458) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293663) (lf 8265096191712208519192) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758963909) (lf 1116994970222805046) (lf 13758963909) (lf 13758963909)) (node (lf 15570862244) (lf 108864000294982) (lf 15570862244) (lf 15570862244)) (node (lf 3277151) (lf 999900284157935664) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1044946176573243466) (lf 1335429)) (node (lf 3422871587) (lf 1116978477548240924) (lf 3422871587) (lf 3422871587)) (node (lf 15503794375) (lf 13690830902) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365787996358) (lf 108860778676294) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 981870489130188828) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 116561118134336) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988130267224) (lf 855785093665898508) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46732801122323) (lf 12482723851) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 16643981352) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 126458870415456) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 891794095985967124) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 85772107743256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 102263037575220) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 882790198487318554) (lf 6241820749) (lf 6241820749)) (node (lf 3522881) (lf 127555697704992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 891820484265033796) (lf 4630618117)) (node (lf 11611185315) (lf 85770363109404) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485877828) (lf 126452293746742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040681643) (lf 6051198665889813790732) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 8456044555) (lf 1187979) (lf 1187979)) (node (lf 846773498580123788) (lf 1116987273641295912) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 8265060189303468556360) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 828744804740546580) (lf 2105533) (lf 2105533))) (node (node (lf 7822122132367603810436) (lf 105561572507659) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12886417560) (lf 7527109346167288709164) (lf 12886417560) (lf 12886417560)) (node (lf 14967005335) (lf 104461859536928) (lf 14967005335) (lf 14967005335)) (node (lf 3227941) (lf 7305703369191469744150) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 981868287690702872) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231119024) (lf 1117004865827602484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 101166076723236) (lf 15101321423) (lf 15101321423)) (node (lf 3244363) (lf 855785095276511268) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 83571943833624) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8264979100320919928860) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8043699252721969889338) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 7674521151578461880332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 119852807651339) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 981886979388424232) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 954875279644983372) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233367) (lf 14227767307) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 8265096202707324796972) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 1044912088491556876) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457325) (lf 84668301180954) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 7527136356769936703512) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 15435874356) (lf 42336097181763) (lf 42336097181763)) (node (lf 12986944727638820388896) (lf 792727002032767018) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 83571339624459) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 8265042150715703230492) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 126456320278586) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 891789696731185164) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 119852807667719) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1008918473160097832) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 123159530176596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260687) (lf 7305703368091958116372) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 126452897923174) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 109955995058228) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 693636815114158102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 936838887815544864) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777233) (lf 8486484142194890063896) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490495621) (lf 954868679756480566) (lf 13490495621) (lf 13490495621)) (node (lf 61029942616163) (lf 122058139828318) (lf 61029942616163) (lf 61029942616163)) (node (lf 3440993) (lf 891809489148756016) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p37546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a8e6c3a30411472e03f86daa39311f427f51c7a31608428e2c3c908c9470e1679116a38303d48de51bf8f5e1ef641a87bca37b021c16d80daa373019c16e80da8f63031c06c830a8dfb02f437e88230f6246e28ddc32f0db546e63048416a36f17242da51b5818e0c32381c703017916de36185b6a333030c06a830aa0b3174c8cc4331a2961052196c331065a41628d9c6f9017946c688c824e903f20ec40f8672a35f0df456751ad869a0e328d5c3a3060146a62e984e88f2320543c85113817a444c10851a78186035418651a58e261c82892c017017a449436b47598ff21d623d3c8230f4d468e11282bea343040c8b347b78f261eda8cfc3af0619453e8a780bca33b0144157919b844a090a37dc6fb0179449e05e91270301421e05e908709c5466605e84e9210f421c37c5197a30a0ea28cac0ff029509ce1a68272a3270b7c1cd519180fe09ca8bec67d22f9463e1be83a4a31b21243c3c83b0f0d462e3898734a31320543ab51878faa1e4c37b46f58eb21fe437a5157810603b415a9156a30b20a43cc46e38dc61f5236fc7f90dbd095616e8254a3071a6c8c0c6bd104e20ec41c517f8eea1d3e40d874ea26f030c06791368dcf1b9c3ee517d8d0a1a6a8bdc8490fd720ec3f551798d121a6c19a8263074943c62d2854e8f0b43c43c24829905620a2380c70101791f6641d87d8a2ef1a0418a8326a2eb0e9487bd0f70f0945ce18a8324a2e30c6c1c38350908b211c42290fca2df132c06d516d89ae171a8b5c1e9073d45a60f2839ea29b03ac8a6515f8d02457a8b3c06503d2055a8afc31522bd459613a80bd224a1d4a3a8c8330ea1458e4118744829b01740a646db80ba1b6a8b0c0e90179457e19290e106a145764238784a2b71d4c89c82fc8ddf20d43775063a22a0bf282cc6730d7a418c40e46c9a0b21b228acc67d20b243f2375c6eb108a43928abc051014944fe03f805f043a44fc13a874322ab20d43a9515380be44fa8a8c1cf034a02f4048914f8df220cc376514d8106011c052514b8f6e1b8e05e86e30e05452637e80bca28f208c3d851458b8e152a8a1c7490ff21ed28a0c6e105f944fe10e824ea27b0f2420b513b8096423289cc8350ec944de024806ea26b022426280daa26744cc05e476b8ed602f2389c8230e2544ce38988230df91dae37f90a302951b6e05e86fd0db61c4c0a846e18dc21daa387c8330e1d448602e9120a2630ba4897c06704a944b640a8722a2570b941cf512980c601ba38fc8350e3d1eb641987aca24f1c7c892c8350df51b5636a91238e62082a889d1130e61066e042819aa24303fc88fc0bd0dfa1b6c389814c8e2b1c5440a8746a23b1ccc383c8350e0d446e3708748a2331d2405e86e10e01067e042819ea22f0874126419f8216067a88ac0bd0ec6444e41986f8a223030c887c0c5073d443603382e90446095203ac06300e9442e34286c720ae1a62884c021006a090a83cc04d20f1441e3639059908a1bac41bc8370d791e0e042819e87331a1482c4397873203541cb43f587ea14d2374c6e90f0543868708784a20b08ac33d50cb86e6432a881c6390d511b9e373882ea203026425650ff82fa06ca87ec68521c9434e8698784a1f7209c3b8c83b0ee11b9641486e50f320e9287cd09b006d43de3758794a1eb1a3436450f3840a0e9a878c6eb0f2a0e9a877c3a7066e43b63ca877b908e1dea875c201074d43a628990e7826e14da872c6b10d911dce3b983a70dca1e62871c84521c3211c3b750df864e427635e909d0ee5437621183da8d3b19f434e50db8626092c19a4821904219ca3edc82b0fb51fa63f488470e4d4366088867aa1af1fbc401878aa1ab211c3f450d3908e2092868c6e50efe0cda867c72b219b20ac3b950cb8132071a864c2e50511431e23884a4a18b1764282c82910561ffa27dc4fb018e1412861c68d06fe0cd2860c01d0066102285fc227044a0d9a85ec225055a0a2285dc5450a7a045285cc06301e201ba85bc1070279420e1ea9082a16b040c09e50b398fe18b457150b1a16238ac2198e1e8d5f1b3435750b1a15238bc21a8e1c8e830bf43a088330ec542be1b68366a15b030c06385c68d5b1a4c35650ab86e21b02854c43d0862388a853c0690d2a109a852c7b32147205438a50a1884e427e30a867aa13b20ac41e509b844e19ea2a6c6950a9a01a42668426a1331a4c354509796ea42561b68c82a127135c06d50918d221ab2847c4b109cd1fce41987f296932d241b68c54a11b018c22a8072a117018c0788072a113018c2298072a10f20cc3e5508585c2197a841c089099a11ea2a9c5530cea1532840c5e10d8141fe36886c0a0fb153c2a6869520f541ce04483d120e541ee263806908860f3c2135071898e41c283cc06301e61144039507780c6131c2258426a0eb018c079845100e141ce24e84c508f541c62258502a0df1af41d2883910761e5a836c6890ace1a72835c53f02dd41a61ba86c0a0cf0dcc36050658d7a1fa4831c847106d4186114828885430a8482fc6bd0ebe206c41f505d8b2215e2278c4f109f2036a82dc67d0d0a1ac431286270c52193c82cc69b0d8e415e4129055908e2112829c1130331414633e86310ac61a7a827c67d0d121a7228cc5170a3200da826c6b506360dec1a7425d84520b8c12e504b8496099a34cc67d0d31) (ReplayFast.packedGroup 6 0x1bbc3d7484180ba21048528150a5371c3c3765299835a023a94bc0e1090e00fc8855295808e029a949c5c32523146c2c3528f83c6042c0cb528d8b02414a945c08f2472082a944c0f121130134844528782ce055a942c1dd065e052a941c51b0b72161a940c17502ad49fe071803f091e024a8adc28d22b549f6185927b81b213fa93cc61b0cf549de16f839ca4eb0adc360527387ae19ea938c32f01f6470c38a814aa4df1fdc2da526d85be0ebc930526b898e109a934c5130a69455e8ab82b5038a0dcc18752678a1215da932c1e90739498e2e48502a4c303d4186525f888a109a92ec4b51005496e1da86c0a4b31f5427452578206059c09e525583d6055a929c16922ce007489451238e1e448a928c1690e910c1e1708306a49f1d54389916084ef0d34168871d0ea2492c0088276a49b0ecc360524b869a07640c052498726036a923c2df03da474a922c1ed2125457e10c827522be08f2921c20b0e6e005a1fac51307e949062eb84e2a47f0f14207523d8bfa109a91dc20b012248e63778732a46f167c35e5235849e0054208509385da424a919c7090de148c6383812ca45f0c541a7522d891e0242846c0f3211948ae38791f6a4530c943b887970749489e2eb820aa44b0534911d0a3002d488626384fca43f0ae4360521d8bfa18f290dc3b10d8148661e78408a42f001420752158ba2082c909d18b029948463a587b70825483e4019122a41b0bb432f520b8a5204b2904d0bf0485481e0a691a5030548163668346a4071354900c3cf084d47fe339876ea3fb012c89451fb878a10428fcc10302ad47de0eb80ff029947d63e584e2a3e7428c0a651e781fe073c37686f30e3a1cdc0c0820906960e841ca51d781de128c05451d58de24716389814ca2b70b1c10c915b04e946ce35e879f074d46c61e9867aa3570bb41ce51a9866a45c63bd876ea2bf1cfc3aa5159809244a28a8c44d23b9453e3a390a302a144fe8a18410a27b03fc0a8510b80f6453a87ac05f23611b2635886c8a163037c8a850a180d242822a6c54d0a9d1d1602f874484e701fc139505d896a46a2423c2cb2355210e04091c48b6f130c2db4841897644f241fc6b122b10e663588398907b18a4858483b83a2479a41ac06923ad20ce03491d490570b3c89f48238d6a457a410c6b522e1207602a824290371ac488548198d6243d22bdc6b30af515de3598576830301f40c0424d80be0932049c07b012509d603f8274830701f40c1418580fa0612209c061082510460308410811f01ec04744638102118a207c061081d105e0308416882b018420a425380be094a127c05f049d094602f825082a301740a8414f80ba053a0a5c05d029511860408460812301ec048409580f60252194c68106510c9e340832686571a0419545318cfe14c2297c67f0a5d14b633f852c864b1a04192427780fe09da232c08108c91a6e33e869a8d8b1ac4362434f8d6a0d3a2bec6b30af915e63598578902f1acc82e43558d6a0d521a9c6b506a50d4635a83508d3f19f434f452b8cfe14aa363c6b10d8d1b2e35886ca80df0194037481590562082403c82b100d1dfe415877e8e9b20ac3a64811907620723e2c83b0f891ca641d87288db3208c36c47e590461f9239fc8230e7d1c264118708900720cc8d947bb906620423d0c8330f751e7e3d0879e8f1b1e843c647798f421de2397c7a10e5d1c6e3d0871a9003200c40047ef90061fba3eec8030fb91f2640187c88e5b200c3964809903620223e3c81b0f8d1ee640d87b88ce7211c33947938f2620623fdc7930ff51f9e3c987e68fab1e4c3ea47ab8f261eaa3fcc7f9102d202e3fc880a8fef20543fb4737902a1cda36ec8350db91b5e41a86d68f4b20d43d2473d906a1cf235ec8430d7920e642086bc903b20e435e480f907e1af2406c83d0d7919ce40e86728c9b203432646dd901e193200bc6dd002d1b6636c80168daf1b5c00b51c380be470a8f5c1cf23d547c60758047225109560338254a2e71a048b951038d22440a8f7c6930d55432604390c8a16f015485b50bd810e42f28f6c059211141c6079907088f7022423d40ab810602aa054c08301510966033825884af019c12b425b80ce096a144c087051141860439060884f01a4213415780ca055a038c06300e101de0318076814f020c05340a581060292039c06300e5414e0429052833302140cc4197810a065a0cec0850339422e025908aa27703cc89d425d80ce09728f5c07d01fa068c0c051e9894613fa8d6c6d30d8144e63ba875f90361d7a3a9d1390ea5465636890aaa31307648b0918b041145860ec805f065e465288bc07d222d0bfe16582fea22f06143918276a173171c3c7c51b0b191c8e8c48722877f0b5402f81d9235a0efc88b474585aa07641a69117071e0efe3a288230f1d0ee61df86bf07711f0e3c987c28e93012c85c406f809201ba38ec8330e391be603d80e1052e00f404746df802e1b7c3a446d581ca02048b085d70daa1be28f3c0fb02b6052a8f2c2c101da0c328f1c22323c30bac89751df85ba0c2a37fc1550aa102f605e86ff102a1fdc2d85075809a41d28eec063009601ca8edc37f1481476637f80bca2c312c48b051d7889a01ca8eac0f5098e036a8e9c0f50992036a8a7d14f01254746520837f14a901be0b2806ea39f0b84186470b902a)) (q (ReplayFast.packedGroup 6 0x22ae47c824b115550d66b9842b1ae1508e0319422a8671644364529da53a0242914c313245150c6034806700c610c46eb542f84be37baa14c0d3019e01a40329428a85b1a4ca15c06900ca144c2a854298aa2146c2e354278676034c067806900ca171c349851b0aa150966fe815f1b11508ea118d6d00ca018c0ad8d88a847018c6d7514fa29e094aa10c37f1032507e1d2941d8f3e213a6f8c25f1be14c9e1ba9326a83706440e254198ee20c9aa0bc0d101820c3244ac36b077922064408894a82b4e648bb5413a1ea005420b541180d2019c312540f859243d2877c1d703b243baa06c111020e0712a05c3c5085a103aa04c217280f0b5c1275405808e03ac03847bf8f4e1efaa01c4d5084d500625093ff87a211ea2c0c5810f054ff6882912e8f83118c32a87f90f814fee1b786c0830b15d40c246f5858e1bd289ec1d722794fe602e81df0e014fde28e867aa7eb030405f83d100ae00da9f9c58321054fc61678252a7df11a4949520783ae03fc0d1815b240d4fb60758072a7d709d43ad93e98f2619529d1d3a30ca94f9e20380550bf14f9695e869ea7c70dd40e381cb020a1e0a9f0c06500c605b244ac85910da049c42f4881a7c222040928894a7c3048c09088da8fd31fa40da53df86d61b029eec04900e94e76333866927394f6e3428698a7b3071c0e2804f01514c4632393110c814f5e23884aaa60b17d42f9805926094f5613d8642a7a7192c04693d1901e1f1c24d53cf8266072a9e6c5910b5215da9e5c37501460afa9e4c3ed07fe00da9e3c37f074d4f1602980aaa73f1a049cf53c3883e18929e0c3fb08b14efe2d285dca77b19f42b1859d25594eee7f68ea5051e3fe29dcc6370be54ede04480850b154cf61e491249f174cf42ed4e919d2206947c553b589e617aa9d9c64f0d8d3b1e7698ec7034a391a9d8c8270ee245da9d7d21304214eb619393ab8ef220c434e53a98106021c15f53a78626048419353a586260c9a9d1c7f90e014e8633e838707314e7e84e9172a597209c46ec77122e5225e2cc867d0ab220e440687dd259522161b9937890df156c430c5090a59216e42d888510c2049c43748858246048446e485b90b6221409288969d773ae471c81a51d754e76296939b864e4e663bc87dea72f14542c65395803600b412153938efe052419b538d857e032c05f830ca6d31ad44084f59a6d23db273dce7b1eb13b56344938c9cf74db476a81a91cf54dbe3c3877ca1a343444254f59a6de3d629b8c77926e14e46118938f87ba17e29c6c3370d3a4e2e3748830a7130c5486f53878b5215e29c2c089010a1e3a9c1c373038d4e06344831b064e45c419b537f86e60eea9bec68906360dec877537b8112021c3235379810602140e35377a60214aa9bacea3034a3e729b9c6930d9e1aaa9b8c8310d354dbe76481ad1ccd4db60d181a51c914dae0d48e82a6d33a7c0d28f98a6cf014c05453658d021dc4408829d06554d8e116867aa6c301fc1638700a6bf088c12b5309a6120dd4053535d89720f2420b91bf08c90f4e1e985130c6e102292fc3cf24bd4d6e25e83c90c12105a9acc60908294d5e2e785b4a6ab03b415580a8a6a707941ae8196a6a31a2c363534f85b60c2a9a6c225051121164228824a69714742a1867a8677019419d5349890611fc72553478d9a4d16349833f0d550cee034855286670ccc334833a8deb0a3c37a534380aa050a37ac08f0dea46429a0c61d04ad4cfe0eb80ff03014cf64008838a417010c905533b810e0b9406d533981f603fc71d533782221e0a99ac797074d447e02e911ea38b075c8e2872103011d4e02c803681370c141b8809b057d0bee16382fb0ea64642999c2c704320a3413a533189821804208532f81b2031c12b801f00e54c36266930ca2670744899814ea65b07941ae92cc861f0de4137836086130c3c0628308a65743343cc5329870e413c82b90e4a64f028c0e553258782491c2f5532384963f3a990c5db263f2004426531d8fb6212a98dc6cf0d81051e08281968283051c00e8140a63318ec84c531787ba14aa98ac2e507394c4e28a8534a6230b9c85e530f81de1402986c3d5084d4c2e2f585e70782491c1dd530981de02a2983c05309424c161e88408a6070c4c3bc8324a6031f7441c52ff86260dfc1d290c304be0c9297ec5a90b22176a97dc5150a6d4be628a8538a5ef0df41a952f58d0a11c42c392f1a5e21902979c4010a714bc632785a50d894bbe189837f066d4bb62fa85f300b20f4c20452eb8a2614da974c4010bf14b9e2389282a5cb16e42c452e38f124b868669176a5bf16942c452dd88e2161a96dc72d10714b660c88588a5af16a42bd52d58fba20bc34e52d38fda1f6c29652d18ce20d52967c6850d394b36172839a8fff1ff43ff87d9259720a429686670d394b269648326a557167495552c98cd21a72963c11703954b1628a8586a5870644960c51b0b114afe1b686c0a54f164c95352bda30a0e9a95dc127036d4ae61408642a56f1af4331869ca56b20dc18a915d06a94ace8c08698a5630a041b052af862a0d52956d1810d394aae03e807b040206d2954c8290d394a9e284857ca2d30b941ae9168a54b017c3da914722364524006824ea547020425e8802a543007412150cba1960dcc06d8083038d48e61049239011d4a7e02980a6a53b) (q (ReplayFast.packedGroup 6 0x21b2286c67300b614341ab45e1a5d6509c4ab85570aba25ca286c15d085a03ec08b842900d20194031816d0aa621d42f085b910d636c40e8814d0e221c6437787b70a1a2142435d1e9287221aa43ac875284e158c43d486b822e018c6a681c310b12146216842901a6034403380631baa214443b86090cbe3862428c0d30182018c2fe841709fe00141e4847d0dc6383c24f8d588a1b01a4033840d10ee44cc34a886d0aba21ec31a862480b719cc07d8357022e10a40328063288a36dc0b681d100b612cc20684b91c5621dc0a68e2722661c44a34886d0dde384c1f0804310d61b8c24f8d5c80b751140318673022e01940b688511b6e019c6ed8d8906ae016c1978e092896018c339811700ca05b46db8e2b0a1a21d46b785eaa897074403380631bb603ec9368def05922576072911e80b721440e8806300ce376c07d842901a2030402d883b0e22512c3b580e701be03947158d5d1bde47a470983c5008625746f182ab0615512e03380631bb60b2416a8def28aa3822a22c0630ce647560ad8db69b1319cc03191d51b1205746fe4d8980ca018c6c451d5a896018c1ab91d5288a37f28ead47308fa19cc031842923d2355c01d80651b1203ec6d781d123aa1b8aa39c673022e10a401480191c3547a606980c123d13f062f88fc0a8e3034c06880c128df49842819195061551b60e8946b81f60532a34c0290032519e24e907328634bec2044e1ba5d610226c6c297011d14362e4850c86af01a403186731bee0d5c70f450d8ba61432371c1ad0dc5257603f821d0dad1b8e06f809086af25742ab835700c601a40328d8d02ba045c067802502da519c43a8da12862154a1abc95d0a4a01a403185291c1a155c0328d8d02ba03ec371806300d2356c08b8db30396037c1ab46e3885200a400c840900ce01a40318dd700ca363498384a31c36387404084b10dc637ac16480e9223e07446d9546780c601a40328d8d02ba045c6d9816d034621624aec11712b95126975886c92bb4bac4ae495792ae158c4b052858e121c821abc06300d201946c681d101f6019c6eb80d1019e512410587350e661c4c38f92851c0a0eac1ca834b06ae47ac6d0544980d2018c0d68d5b019e03040348063004a00640d081a328920292a32c1ad247539fe01d80df1cfd518e034806728c31a54312545f8d2a1552a2ec2970125516e2d887fb0e31505e16490628dc7505c1dbc3b724b5139e37184e6a8b320c434f54578ff616c2a2ac3af282d1b9e373869ea8a71de419554518cf219dc2aa544f9bee51162168df48ce719cc8a9c5a50675446634d90fb064d35be06880cf0da20e724bec6d10bcd22f6012801906ea04f245dc21d21e9215616791528ce725f403480630ce620f442a8e1f1ade387471184371c1a17c46e185eb0da2505ca228dea90ab01a4031883d117638ac71a842b0966384c2f88dc90bd6019c0318ddb042e01946c880d1019e1b44a0b8db71bde039c12f8855073a382242ac2c903a2016c19783a3049a215488c48bb80d2018c41e806700ca10c42168dd91b1e38bc70885f11b8e17ac36886cd282e36d46f6815f04be22f445d80e500b61a148be882520aa1b1487284c10746215437e544d908a45f2a25c06900c637dc6fe84311bf519ce21480d3018219cc27f54499b420db40cb54418b7241ca979c29720c519ce4be867306764bcca2085f8a88f0ed4930544584be22d2a21c25f281d51060128019004e20748408375287f49a40a254318b720662a15c15f03a20842979c67312fa0cec012801921024bcc1b7840102894eae9b893a4a5e719cc4be833b093a420420080d1004a0064013814506ea0a243234ddf8526377a6f8c59310c135f69d5917692fb25f44b74d758cd20c9a6b9c8271ae31dc49d24d6f80d2019c7f294311fc519ce339806900c635ca339c0631ada35ec6b794270d261b346bc86a9086210b43398d771aea35c26b7c97d00c635ec9f080631ada35bc2188435085a35dc6be8d710ce635d443a856912e535d6031842900b600a400c85b925d6178483985f1081235946ba8d6708fa128ca1c8081097235246f88d629adf018c6bc467380c6019c6b480d101820b541648d6f233e35aa110c221043e19ca90ec7b3228e428c8a4800b029925f62e4850d0852034c060806900c625f42818e1ca1631dd43a7826892fb10a406980c10a0625f26f8c03d216137766f88ddc9c63228c100893c92fb1434a1380d301a2019c0318dd91c56158c90e897d0c12197c718523380fa42c290ec5630aae2584899c69528553d763b8832a9cff06b49194e6b9cd63d740d48e7e9cd706b40d18e6a9b0b144c97949538d0a1b1242bc4710c811bf619782d522651436286806900c61bf42eb8db28dfb143403180691c3d143626e84e1284e10c4219842b13021a7c4138825105e1f6482a8801287e254c4ae85990a6214ac2ed86670a1a142c37e815b243a21e237ec85700ce0194031805b1b0a261c87286c503a60b5437e521d82b210a40e8814d0e321edc90e841692a7137c4a984310856018c2008e12a87f10cc21880631c6950f61be90fca8770f24230512183ae4482a1cc0cf004a06649fd8782a86f209c3b883249b2b4ec434f4d4f9a9a35946a481a51ac535366a68d4f035236526a6c1ad03463532919c091246604b2a0dc36f2835) (ReplayFast.packedGroup 6 0x165c5e7557d8b22167451b54b78cfa52daabdc67d255955e626f85d8aaef29bc2c88a70a56719f49595575822e4e92a5bd51f101a19a4a5b4ce999d22a2c2cd8aa499d3168c2ce8ce8aae703946ac557186fe413ca8588250b9a415440c556f822e4beaab6c59b0b3a29aaab5c5a3143555a6ab48ceb0b462a9aab4c59b0b3a2a32ab3c201278d5596ab28bbb0b4628e2ab2c59b0b3a28caab1c51500b2015429c53038d024c0aab0c37f20dd557e67d859519bd33d667a85910b2e2a4267accf50b3a2a3a372c6e50d3555761bf9228aab70f642a555578b42555aaacc7f90f69225e0938896aaaf164c2cc8a9899cb164c2cf8ce49a27164c2cc8d12aaab0494a71555384de0b02aa8c2012a59553e09189c4aa9b4e6c298480b90161ed212ac01f04a9552e35886852a3d55262c2867aa6ef19fc9bb5437a86e413a38dc6b10d79058e3ef871b02c5551e2ae904eaa8b1a5420f854aaa87014405555418ab2547aa9fc313064951f61b7947ca8a7514c35e5303a6061af2151d05f054554f62ac953b824e538aa9cca8719b22a142cd8a9099b316742d18cd8950f167c2cc85a1150d54de02880a6aa6b08048d9553386fe46caa98c2ef057554be2ac94e3a73a538aa96c37f29bd54ae338852eaa5303bc0535527a1f61a62a92c523032a1622a91c7770ef21f7435e866b0a5d5486a4c852eaa3f1a049565301a60214c2a8ed0af06c207940cc5437862650daa8dc6950cf554667ae869caa2f022428c85350a6e0f440998036aa2b0c44a70551386263b52a88c0d70739543e33390e4a5531e2434292a8aa1b0dc498d494f80b6253aa85c37f298154260798072aa0f045c8bb550586260ca2a81c4f501b554060928326a9ff1b3436054fd8a3a00da8cbd1970d3953ee346837f0d8d53e634a854aa9ef1a543134ccb8aba332aa7ad0e1245d53ce35a93898d024e22a78c37d22fa434c91754efa2ee43ec8be54ed844a17d2a5dd4bb109553ae2ac855d199947fe18991ff274953a687186c6a9cf0fdc9dc54e583c6042c0cc54e38d3a526e41387710fb2526aa70d4370d3d537e3b993a4a95f1ac4a574d759022203441390cd1aea1a6a30fc6350c3d537610081b8a9b718d42f954d9a60214ba7fbc6930a95187e348861e9f1f3fcc7c785d31fed535e125833887770cf41dd54d5824e04944d14f5d9eba209aa69c5092799534601b831f2153147c33d483d907a42a2a67d0cd0fd953362ac8530a9970c1416154c9a55e43848b954c7908a1a72a62c3f70bf135ce6b9904ea9871f7c3bc93a4a9834af482754bf880a52f612085f8a97720a48be54b9955a049c68454b7a19a0c9aa5ac67d0cfe2f2aa59d0cd274952c620284aca95f2044413917ca95b0df441154ab8d62204441393da91b3016c46c54a98d2619eaa53c6950c79529610081b2a947049c1008edca94304140a2549f840232daa4ec387104246343634f2b9dba3c942e98f2aa93714b4a4cc671064d4ad635a92b4a92f1ac434292aca303460434f54958d122e32a49c5570ab22eda3e0c4bd0f814f4e2d193d2a6531a34994528b81be4a2aa48c1eb250148560ea9214a2af03b48ab4859897e216239fc0e50e7d35be06f8d6e8deb038437a548f81d20c029abc4b526ad21060ef8840a4e3077493850938106424aa2ec03d28b921be2c9886e830b076c0c2535989824d62916c0e32459471607f91c4a53300ec94c52d78b224b5a139c2d104e54176073905c908f0394423548d8972210a2dbc1e10b6d0e6633e8398a91708ac12c51e9896247a26c9c1e71b2552260f389728dc700ec37151df81e2477a9a0c2eb2681521e1bf8818a90b07b48d5530981de4c22929c0f124a520ee02e883a906b03c441a506d8cfa41b22c0c1e70b01520e36691eea7db011c9f65481867a4dca946c1e7251941861719060a8ff06442c5547d832251ee2c4867906cd51e603e807f255d51de26b947585ce036aa39c191247151c631a86a8a8d3088c897546585ba096aa2ac22304b1512e23d8646a88b0f1420953f1843a4fc29b5c05502891436286936b1ebd510e07a85e4a87303c418650a99c5e42a471a458182261602849c06301d6424aa03c715029d4ebe023845527d94d8610b82d504994a560759294a50f01240818165027d48e628a8588828f079c0a350ff8b2e43fa8f4c3c708fe11828a5c39f073a0dac1b351338c22500a745c0f308aa01c270cc1130b0a1e0a6c9c4cf0b06171a6c7c46f0c81363608192869b171a5430f4d4b85020aea42ec05301491e9621b848f007e038c25983c528161ebc8a387a50f9e0f8c2ad84e290b301f403081db2296502a339c3c5096649fc3789147081d1786026845300e1125e2cd849686af1824a03405b80b60d5c339806500c6045c2148d91086210b421a8d8f1b16364c8f494711a96361c2f0833b00ca018c6c88117210205b46c085f102c206b46c18859052e0dd442e473f835a363211ec6f10e7e08f26d8c5930a1214aa6c4c6c520ae1a726b7c03b28c9356610b94429a9b045c97549738b0606624aec1d112b9255e0e893ae8eb346443ac936090d7037c91c485180f60204745450d835a068c738405b8ce6045c02d85e100b61434339815d10a221ac43ac6cd0bd521ae031811700ca05b443d485180b6018c339815d022e01942ae92eb02da)))) (q (q (ReplayFast.packedGroup 6 0xa41ba94ff0c8e134411f824111f217cc1e8847b1a2e254282dc37b2451345e26880890cea148c01b80d12822197a4a8d1450d2a492248ac2631ba123e626880891a2e11e497286750a4600dc033806901a2016c32f8637129e254447c8915070e416a972c479228a183c924c67b281a0c828a2c4d10112197c0688037031e4b9268bc62904621344327847b00660f64190867b0d06183c32f80d50f06071408b8d1706561dbc3bc905510621a6c6208d2d29f632da68bcbe117362f8c672d3a1171100a61ba82810c864924014819128f652141b24ce3977a137c5da4ccb87c2155c82040298052492414086430c8e1344672847b07b20f4484183750d825924369867729b6197c06a914480530a04321864709a2339423d83d907a217e41188ccb2492117c327837529fe59241888029056a0b8418681cb038e045c0bb8d190a6a510c67185a51a5a15ec3f687ef219a213419486c50d1a2e2a014d24919ca332c14086470c86134423d83d107b217cc1ba94ff2c9219dc01490830112117c15f80970c9e14d4b228ce306ca05dc68c8d2d18821a342a585a50d8a45ec2bd4ce5a4920a0432380890c860dd405194bf279611bc16082e1047e0c340608037031a071a665d2490502190c32384d108be193c1ba847b07a20f642fc85f3046218a4aaf96490622345c15a82e1210a0c3431b81cb038e045c0bb853528861694a5d8ce5199615ec3f690cd10520ca4a4a869a9997332cb2154bba976254a665cccb19f5345e14086432492191c268847b07b20f442f983752abe17e434b8341006600a4841808908be0afc04b85351a2d59261ba90af06c206248d54d178c52193c68b964506c20d9433b8177031206ec06d865d2b7e1a6c41388250fd64154b24913b0bca16942bd895319c959260ba963aac8f1d443985645a48a48342f2863709fd345e3148d170cba18dc06d84ff29af17042f24d178c9e56fc906869b06c20d9441283110cee06ec82a877b2c7605bc0a4854b0b4a254c61a8b1729ae345ab21cc31194e346c1bf881aaabf1a5c92486d3257d492614086430c8e1344044955f2c8619dc8ca96452492465414086470c861344aaf96430cee19e41ba8089210611ec014839106ca364c2a55249a32a0a04323864309a2557cb21867701120dd405194bf279611bc16095b5210a504431b85f10a0612b21c8c39124915916aaf8375032251ec1b294292489590e0448375215e0d840c481910722036c014847b27f60ecc9e5555f86ea025c18282be99cb3394aaf56418b4a179ab1fc3230a5d58f634a8620ac77154492a854aac731a143448c42ac6f0314061839cac6b56fc34c56338b26167c60d56318b4a521ab17c6851a3558b667b859519b558ae1bf83a4ac531b442f55627a83a1b1ab12c6cd2769338e67185930b2a3372671ccf90b3e338a277c4f709de036ab11c3132c4543761f790dcac4714dcb10c11721bd587e0c88362ac3b0fbc29c561b8ce215e2b0cc5591791585e5d183f51741531e34294c6960f1664583561586de064496185c52629584e189868d1029584628e951aac1f461c271560da1aa574ab05c56713f11d661638758ac134e6429755edabda1dba689cd131a05581e04f81caaa030c4ca8056058b322f22b01c5990b2233eab00c17703894c8699090e4abff521cafed0e32a7d57ee34086c90cd2437aaf2c5992bc943ce8799503a6560c9a305c24b0c1513b62769502a72f06449cb55f985d64ff2afbc5f300b2090aafac69d20ae1b1a24cc5d3093157ce02d8948a92f19f4a4b55f18a0e546aaf7c7070f5d57b686a8578abd71fb43ed8db0abd3137c662539b80a60722437c125273621baaf3d3c90be54c561b3931506c557962c88cf685ef0bdc17891d8abbb577467f55e385ea5082af0c69328e12ee62cd85991771577e2ac8f8aabbb167c67355db8b36336a8f0d1e11b15576618990deaaab1584aaa55d7883e362aaeac68925aa36c2862d0c50d39574e2848816aba3007c01a8408ab9f199c9bb52b7a56e1de4192866d0cd24ab29c3c509270d57362ac855d0ac227aaa58c09f2961572e6d88bd0998f340c2b18cc68c4f1a542e3853d09ae189aae4cc390aae3052ae3c3130d120cd2a49d5c719392ede17a83a497632ec45db8bdb0aae2f2a5d8d5c92926158c5d855c9976615745e255c78ac63222ae2cc250aba3042ae1c5990b263292434c05b10d1008e0428023207553362cc94ccab8356d41b055bf8d0a56f63448687187d56eea53867aab732b2c3188bb4ab6f18b45ef51818cfa460281dc36306ca021cada4fa5810a021c1b24fa19f4240ec2eb8fa49f4317442e78fa0a07b3e8c81c85d3207956d618e831f006d437e34090dea56f20c495b55b3895603bc28155b1825a447410555af8d0a4eb2ad6c3f50a0556ae26f8cc8a93352642bc55a989be2d42a0fd41f0d8d569e11b8324ab4b53ec1bf941eab47426c12155a1824e5292acfc2372a7d5676344951eab372044accc7970751565e10095830371565618e867aab270a5c1955591880214d2ac7c5131fed52dea5b86630cda4eb2ac6c40124d1562e02780a4ab133d7434f5587826e14eaac2c1fb0365560e340872b0e5e433435e95818cda0c9aa52c59d294955fe09081f92a5955f6abe8d110b2e2a92abec5910b3a2a725e7d57d1472) (ReplayFast.packedGroup 6 0x344067890d131a0e741bf8341201923ce349893c914b0dec48b4889a2a622ac49b80d1019e22ac4b7839d0d061a744178801104a415433b80d300d201949ed897f114a243c444855306fa171cb0a88f2914b034c067806900ca521c1bd88a51246154cb0a85c692ff018c704496386de0d8a4acc4c1042e44fa4a7c787122d246e09393a48203040407d852c922f0c541a849058ace5b3a477c31b066923660bb882091a31a4c06980cf11a2253a455c8ab11ab016c4a480d3019e234619d85c707f64c4a456c3fb11b122ae349896f01a6033c0328063004a006419d85a50b8e22ac46888ed11b623bc2ac88ad2de2217a456c8db0ab219dc0328063004a0064a638379070e05b445688d49157034c067833b0b8e169434a867712de0194031802500325bbcb7988ab12fe24144ac88770ab2531c1bc838702da246c456c14506d6587a455c87900b60cec2d286830cee01a40328063004a00640b68117028a0dcc45685990ab21ffc34e96ed0bb2209c26c87d90a620f7422b88aa915b258c456862d289a53bc1bc961f122d5bce4b796ef00ca018c012801902b2159cb78c1432b895bbe3498980addb019c0318ddaadd7049c29856e98b4214c2b73d4fb2bfa430ab72c31b06f60cd2958c36d25615b8e0ac83448dbf085c36f936087771b3c1dd473f80761cfaa47c2cd291d51b60ad946caaaf028c2554cd98b42336267ad55719e9424e0f690929a970db46a5545d81c25172b70c6cd0bcd4a6606f9298ad431ac4b5051798cfa45e237ec05f0df91dae02e876aa1df073c877530b8da24c2a90ec05d24395b7e1738640a27f182489f8356adbb01f48905599809643e2ac9d59326cb1adc14d93652b31564e408880d0f2e4334ac983a8adb7176498f90e4a60319fc98056d9860a0c0c06d56d78b2a2032b6ac12722ed5b4e02b8408ada3433c8bb52bda57a1a6ab67c1212759540ea819670a7b708042ce85da908b21149ed56cd8b522062a65c09729955b2e0268074ad93020c04484aaad8f0214044858cad8b1544b3b854ead8719d433b811480470dbc06480cb073a008ab58d5b5006e04bc0c6851f2d615b0607580a8ad7f0fcc2f956bd8a1214ba4e3c37d138d5aee2c3858d2526079c06d549382aa05ca606cc0d29255ae696681e5038d5ade11f85f4ad6b072c0e38105268559ceb398cbaad6700dc0c6903aad63054c08a55ebabd6534aa74c37d29d245cab57c5b925813fb67e28ea505263fb2b56c5a521c95aae18a9694ad5308e48b9566f846e59bab53c28d07495a962dc85e6ad471ad45cf56a18d661ad463b569f8cd24392854c69521515a7635f81caad370df45db567f811259fab4cc1ed06c55a5e13792f6965f0dfc1be8b2ead2b0df41a856938b32177ab48c37b1719473e0c791cead1f42e42c5568d822e5622b45c2db05c2190ab44c2db05115a1e0628288aca717d4b29968580b217ca916c03f24595a0e11395f6a2d745ac0b9568183c6042c0ab52a180624a82b3fc3d1006d52ae33e94aaab8b57146bc567d829a002c40155c5a3aa36421ecc3d908f53036ae2856318191dce3b983248ae71e1c40f857306a152d634094b4acf750a419d567985d2095ab3bc4d3084d59d634692eeace7321c1bd8c44ace30df41d3566f976e4cac8b9566d88f21902b35c15302d959a607f895caccf54fc8b892ee982b062c2c44c0d981a30442ac8c14ac93192c5824c09ac923022b32c37d17d1598e56c8ae706f62bba8d7c23729912b4656d91af15a137966f28dbe84cf08dc1335603846e45ca689d6031a2559860978170acbf07b42a9565d961e36c458b565b886637da5a6cb4f0ab22d32b29c647233617d2956c67d2b7e4ab28ebc05323ad2d4e5a98b6f0aae2d926f2d6531bc903060608642acaf132427e4adb86fe0e1c56d4cc385d6095a4f4d65713d2159c66156578ac215644f555f58d0a57d26c4c6851b1131562cd9656981331541c38c08acb3402c2eb8f98acaf137c2ef565586fa43948c68352aca7097c6e8497592c626342ac897499af146401b81330a6d331e66b9653198d57260aa81eea56b1a0495a5493ab9230aa647c55917d9322e6458c8f1942155c6574c8ba92615742ac8c8a99af335c68685571a4d594e2ae8559199d5916a7d96450d8d59461be834eac9f0dec4ee564d864246c2b25cc4b070e2ffab24c37f2c8b0df45fb564399aa137c67855fd8efe212aaeec107021219ea48ac9151bc9576e57b8cd10c5a334a1edc51d07b5557e8b9837d29e9525618a831317e1345e965917c92a357f4a7d48f986361a8612590c281831a842fa823f0be6016432383d111f2134404483750182345c36086d312a2197c06880370d26503433d547babba1664aed544386fa2fd2a08cc4306f632124a8c691282219eca06803681830f44268808906ea11eca0093cb05c20c340608037264e04140e346a192a223e42f886a129b645161ba91ac8d43191c268865f048208fc47c864709a202241ba80d105c2451423c86c1006e1b4c291863b0d4244cc9f1c67b021a15428a2c375057e4f2c323802908f600cc1ec9144a5cb533c8b94ccb89be332a8a2c23f064219ec34986d3243d23e6323802912a2451447c524981b6025c9f151cf8a4616228a2c0a3279611c4170830d01864f8a4a8c37505820aec04b91ce91f3)) (q (ReplayFast.packedGroup 6 0x9c00f836f2b81496e2d48952a3a703ec0e895b08f7f0f1c23187bf07c9462602396c0a2eb144c975853500ae495a8b5c5592ba93d6e97580570a693d5e1c3831b069d3cbeaa48366996b015c09e43c185020d941b081112912191a17fccb505fe0f023a0c29701c21d0276bc1050212162265ac1ad0781314616a8250980b32d4628838718093b360e980e70e053b2e347824b2dc939f6826837b22e939e6a0e93c69cd319fc2d088109ccb18143048f2e835339940d481a31cf9399673481ad1eb5360e6c18e4c9bbf189432f4dc5804201ca6cbce531d9e069476e4d879d96069476b4d839db2069476649759c96390472684c1042e0f14216913e878339e40d18e6485ff06a47ab423d8096568a109c03d052e08f4a2e408f8da2419c8ca808e83034a8409e408fae1e4bac04782130da2179c17f85c90782056402b80df07421b0492d897506d604f40a3803101f25c540e7820f0e661c7c0c096891bc20d346f943c19b061b442f385c902b2015c06f83a127be051c09e9715039e083c39986ef0df20f026c1cd8702be37ba1e0d2a11b92057c6c142138426365c3234213a32a1b4436080df2e1e0bfc975808f0742172410987330dde37042f393df028e371402b8ddf07560f02830d6df0511377e0b983b9027a00c48644dcd806204f26e2c3b702e6267a6e0c6d120cd36662ca8a9a9b2f1b442f394410bd5255eaee813c914303fc0c143c181be41848cd83c11b7637046c191891b2d0f0606f86f91bce36646c391891b9d0a0e32e82830c85023e36892eb0bce17ac17f80df2e1e0e842e4972504261cd439991470dde0f04a20808e8783040c0b39254811f1b442f585e7011e0ee407a84c907f6255a047c6d10bce07ac081854500ca14cc02b83c106e60dc41b583ad027a151cb8b937b22d60bb417491c7006e426c04788a11b89023e01e86f91bbe023a450cdbb1b9a4d6c6e143c18da217ac2f383c105be474c44288a0ae4b1b442f3815902064952b91d36305115c86267858327fd5c7e2b8971d899e4ffab8dc2290c26095a17fc2ff25d55c662d880f91b4315c40cc42ff8da24f7c368970f05fe179c83f83ab1b415c5e9b190c89b4306840a381a51b3525d61d686c085ff5c5c21496290da20bfc1dc85e7099203d44abc40109fd0bfe36885e725d61b440d0925b077a0dac0a381a10da258a4b8b84292e1e0694264925b077a015c299837100b60e842e483f305fe255c4ba92a10be925d6b8d85f52136429c6d049578b920e84b8781a1034a015c92b89570b925c3c0d081a52e2e1b4492d83a105fe0fcc02b805b01f25c6cb8b8429034a5c3c1f98da112ea35fe89986428e730cbc0a742ff80ae037cb8c85f12e3a04f40ac81671afe074410887390dc236646cb8d9d052e0bfab8ec0f90206255ab8dd37b006d5c666d284351b4d255e6bf895702be36924abc0df12ae35fab8bc6d125d6179c02b81a12e1e4f7c0a39717034a06840ac813d02065c56b8a8da4ae2f1b4406f970f034a4bac2f381a127be051c36083a10b9214946d2971703a6084439a87e50ad55c5e6ce83ab1b355c560af8d7eae27030c06b84feac9b0c6c1a855fb83ce065aa47c6b12bf544561669115291d0bee10c828d05f5471e01a80332c99052e0e891c702955c460ad8e46ae1f1b4483c85eaae1b069401e8090ae171eac37b570986ea53fa53eca8314fe16a453e522781e6115428193ed09f61314255503d81ce489a7d0cfa120795c1e5268a1b04962a82b82c6350be95c0e11482e3225d44de081913702ad42d602490b4ae034a9420890f5801e005487a4a07940e32c44f381fb14f1281eb808aa703f2281ab80c2050402268ab7fc2e1236a4212920c43124815566aac8654ade3130c25b85d88673017402f8338a4470ce4b78805d24455bf6238858cadf70bac12d56f9824e1684a7156f789621392b7ac6cd21315bce2ce8f8aade30cd419c81dd02991916137864496df133c23d49b58cf219dc2a749b1ade226d42ac89b0936f2d945b7855b136d5bc62b3856116bd5bbe2d881830e3e1fd2b76c5190a69599e23c8586ac2b147c2a855af8cfa168ca575587a2ba0d42a24c0592cfd4c3e24f930ea2a71b343545127a1ae15e2868c0652076042c01b4e3180fa000400191269ae31a34b33498d8d1a434440c497f878e011400b49758a8614f49b1496f837606624b0d10504b1253e3578502927b12fca05492d8966502a491c4b90792103a490c0fd039e060a487c10b291124360ef815091f70f1421688f38a520f8a46dc6e3253620ea456c0ef098a127c053802108f522ae4a7879691134b8c1a8487b8b3254ba433d0fd10c735c4424485f862a56ba069c6931156217c4b7888901a6159c2ac80250032218c09e944890c70194031834102e5217e4b7888901a6159c2ac88ab10be24b4874886690bf25bc44480d30ace156419d85a510f6218c47988db10be22b4ac3486391f643a443148f386fe57fca2688ed8462228e31485f490f725d4874887c81a72224455867712de034c067806500c623cc47688a30ba20814718887b02da263419d81170b8e58544868921290e23468719176914723b445588f3121e228c486898d2a5a23440938960921f22ac479867701a6033c4c6833b0b4a171cb0a890d1242521ca0e9670911322ac44488f3284e) (q (ReplayFast.packedGroup 6 0x1ecc9238738af5741e472580f300e647748438e3f1c9a097c6408e471c8a1ecc9368739a1461ce47245087809638fc12f8e45267e38e472380f100ee38f40e8815904c2395c10b805f009a392c01091331cb20b5c8438e5124da49ac72485fd065e501c12950879c72074403b81591ca6039c84384370bae12dc72784cd261a1a54b6e8e3b2cfa138c23e93f31bba153ab3ec7cf0f961c4cb3e508789620204073844d211201dc0398e4b269200848998e592f52390402f82d71c8e05a47298e390bae10dc0e89086af53113430c932f084d5e9e03180f101b55e960e982cb10055e8e03f82d12291470616482cf1c8a47047214753a3621d4a0bdd79701ce05ec3e797751ca55c6e16282c705920b347218e412e363962bd0c4d709a2395472780811c7a07548a491472f2e248abcfc3af1c8d5e761118e3f1572007cbce8072957308a411880c701e603c472282bd15725e76226964f888e17da55cc2291c860a347298e511c7a175c01a84272c9e18642f28e5704ca2ae2bcdc45500ed5e6607484e8af2f10c472957958bfa0962405c4c1082918ce3008e4b085e4cc4405863284ab095403953eb85a64faabc9c3c9078e39347259791888e5d9a45dc07f1175204e079881308524772bc5c0e51c79204e16b84c10c125e3cbc588130ca95e3e131825f1cae38fc6a4978d22763942bc6c609098203a47298e3d2eea10c4ae6d5cd0f9d5e2e30484c1228e458c208801506ad5e2607281d5274520ae12f828d10555e1e0f684c900c603cc99d92450112191abc1ce3d27d30744bc153a38c06098c16493a3001a093c9f4874aa7470b2402f93a2af0b38e42a28e54af07151471c578186de072ababd7571c8d57368a384149d1707a4ae68157003a394c21884351ca235247458e56ab9b573472357579c7a073c71d96812b9b05a46a455b1839e38f28d2d1a51cae098471f92511c8d469699f844d234a393299fc0f124a73b1c03b51a5a512392c078807f05ae017c30484c1078a38f4723925302d2392403b842908aa1044bab8e50a27b00848464ec782d2391a640c609078a130420b423b84320a3411d9191187f4b8c48b4c05a27a469499f4bf38c1e19ea5a5c44522652d161ba809703952cf65db932b2b4d27de709842b1c5527a64f495cd0ad2158c4fb499b8ac656c24ccc999133615644d042ff85fe3b1a59dcc0519020dec61f4b31980a0dfc1be8bf2965f2cbc5988b3d070e2d2a597cb2f16760dec5a2564f8a7a150c88249d393a6271a75fc16102be3afa4e9d64f13cd271e4e389d2ace73024b394c8f98125e041be8aeb06fe323abc0d64b0ab2300c1c38c4eaeff328c658855919755df62ac8ba90ab2049c53849b7994229dc0938bac936326c44db45498a9219eabbdd3491e315de6bbc8f21090e3942bbcc48f08fe393abbbc3c526615dd625985d7086213a2bb9c021084d5dc607d876aaedb07440a756f7809e0512b47c47f230e553e3e687bd08c5535602b8144a30f11fcb7b44e5a30e13924e4d11f243a004c2074915922a38024e3c9c7139126aea6a954f147d269e4d589a6a5a71424969857695d70df41bf8bf0935726ac10281fb142126ae57581f91435269e4d589a70402263a6e7c5c72d1e036a6e5c111032d36f66e58dcf2eda373c6de566586fe5992bb7cc2d18de0dec6514dcf9b9609941308dceaedb098c6dd576b8d024f4a98ed31d1b615da60789767809a01cabb2c0f100ed54ae093952b21bd5d8e10090feaec3144ca8d56c18112021c04283690cf21632869c1272d81365e82790d3209914362868d96ad931004b64559b8cfa566a73cce79290d5d7e1fd9268ad1f03340648089010a5a3abaed0990d9e0cfc35655358d7e4de2a81c083010e1afc160533d810600ac00d8085038e0512771c293051e3b8a24dc08d093544962ce95349ecf0c54a814e9189724cf20bdd147124505e60bc817b224939ae7488f669b0739ac6c1575b834a082abacd14708215d5e3db8eccaeab0dfc6f9575386d60d92858d0b106515d46986926b09515d3e01a803306415d36ba68a5f0b32296aba6c59d0b4231a2ba5c0330a421634afd8586ae9332742ce8a6cae8f2a542cc8aa4ae8b5d142cb859314b55d1652e85a118cd55deabb8c710b3a2972abbc5970b22297a652d5770b3a165c65250af8b36168c52f419580660a0418f92b90c8e42bc268819508f552f620394bcae870a041b68d4b2e830b0407680a6ae7f08fc974562786fa589cb38573d8632046c193573b8b3a2042b9cc37d115659c2b9bc2ed0c855cd6268920c96ff2dfc0938a44843f085c10f8324ae67151422b53718d124dc4a9f57318ab22f62b97c7ad0fc15cb624f80ef098a13fab95c2c9049d5ca637786e2ae4f1eb43d1572589464a7a94ec0e31246120c94e571783ba51aab8ac5c10bcd4af634492bcadcb2a540928a3ca2ff15642b08a0291f7010c47d511581d24452883c68d0d620e1c883460b8d1e182a133d17f04cd5b7e1af928d0cf554c61bd904d074a09bca9856c18b42437aaeac58d028e161aad8d5b10aba5752b4cc27d215d5a2602780aaabab14d44fb55b18aba144c4fb547f88e251faad1c3870d1218b4477938b22f955260f396989bbb146c1ec48ef849623ba6e5cddd1b950c5e18b8326841f174c1075441858e4762013c035005a) (ReplayFast.packedGroup 6 0x446c9f840b19c7a38e40e887390475002e6a480b10852002c72880c31ca65d9c21b8e4a8163394c1968e410016394405884b51caa07b472481eb1c720cbc71e81e726722b7c2eb815f1a66052a058c00b1ca2073471e80b11c9207a40f281ed1c724ce472a97b3029a1c643ea905c8163002c7288adf079602c471e832d1c82017c0e682d523b21cdc65e8e3903d639542e98d3310b20842699c0c301aa0e841d1830d1c8921660f588591ca932f61968e410016394456f82d5229d02c60058e5115be0cb4720807d016238ec0f181e51c72453c7244adf81ce38f21e5c5fd079639340058e51065a39046a48e3d15be11342238e571c96394c30185d71cb210541e58e4d001639441968e4100be073465e8d3323b2200c3fb87cb09c611f484185710b8a16c472a4d33865a34cc7204cbd801639447279779078e553c2714adf9c7a0f2c726800b1ca20cb472080d70186109c9868021079e0f5c72784a700e202049a4815902aa38e437e8e4903ca07b471d858f1caa15d465e441580fe0204721863f1c9d0f2e20a83ca8c2f10ac91f43cb801639441e58e391c7a07ac72a85d31ca6179430b843102aa27aa20ac00b1ca212cc1e58e3903c638ec03e81cd065a390402f8e3d01ce07a472482d52292451c06b80d5085210549ac85fd0cbe396230bc3cb1c7207ac72a81e910b239221e5ce531c7a002c72880e72f620f2a005c32d1c82030c6a48e3d0016395c56f8e450c2e09847238e3f23ba494472992591c721ecc85183ca8c2f38f472991df0e32494c71c83cb82be0cb4720976d0796185a929cadf1c8a352472393610016395c1968e41018607a492881691c9238fc89482d5042e0084929824ea6c31d2c8efc7b723be49660058e571a920cb47208429089611447268e4b0c0a511256fc00b1cae352471e832d1c82073413182c901ca477c214844b08a239347258605078a5c049088adea4a717f430290771c99477e6a480c323ba17d4005cd491c7a0cb472091df1c8a0b24072800aa3bf115406b80c301aa51ba8b0d1950a05002e6a484550186002c1ddc15900ed002e6a48455065a39048b08e5523be494c03e800b1c76078c0f28e391c92496419783baa2c345840f58e38a2c3079c71d81ed1c920cb4720832f22c20eee38a83baa3bf12fc8ef8e4c877739241968e411a9244ec71f821708aa030c06a936104a6097c2fe8e4700ee3914a239261077618f2929cd4908aa0cb4720805f039a4764851925328d238e2929c0c324a55ed60b48076a8d338f41968e4124b24ce40f286fd1c9149660e6814ca3bf130c25d8e591c9e0f548994d33859e18fc7214d31893a13fa56fc0bb065a390430284bf04a239540f581ed1c72185e1978e48879707340f481e5079638e2196c32d1a91104e71c97b31c790f2e99c814c865b38f430b81cd018603546988d3304b644bcb8194690bfa007c10a822b2f3a390c71f912900e639340ac842902aa38e48ef81ed03ce392471d81c326720da41a6814d159e283c3888719034e5d842e291550f6e2b7456f82730826142414a83cb0659477e06a912f0186007c894979d02aa154a30bc0c301aa185c71c8d49225e007c763cec72251185e06180d5225e007c30b81592252352230bd7031c8601fc06a912f003e096c02e80c31a9201cc71e842923be187422586171cb2394c7288e4905a612dc07385d724b23b328efc0d5225e007c0618d4900e610a471e97031c8601fc1118e3f04b617f40e68e4d2f6a184c72b82651c8e39148ef8e5101ce12cc20a89c90f660b448518e49029a079499c51df81aa44bcb81822324c2477c1da82c0af6b393406a912f003e030c6a480732e06390c03f825b039a396426082d31b1610a471e84551ca2039c4e457b382be394ab2fc1e92cbd216606180d502b23524894801f10b244bc72048599ca6352471e815f1c72078c71d8159018644a4025804d05aa21642fb564f8fee1eca42ccd4902b217847258077089a11547268e5101ce2162835c37105810c2e153830a8c2f18746a48223003e01cc30b8e4d0c32593a30bc01f00e610a471e91290452390c72c82d300fe17f420584c1082a5ecc71c81691b16185c22a91051ca241ac0738e5503aa0cc2bd9c1591c7a0ba40a481d1243a03940738e451ca249841d7816eaf635dd43ea8718af5f0f1c23157ad89661f3c8a3940a8c67392c1e28632a65b112c6e29076a29f077402e832f001a452436d91630022094a006c00b001a453a8f9c2e92f1a3902198c5fd0852107c7268061066144fe14682fca27b0e84b1b5059896a4162895c1ed22551cf6034873ca21b03c4722844d1c36395c13182651c82443471f4e1b9c7a01b4729815f13591cf61ae858103da1cf472785830a8643643c1473d89a607b499d8e5301ba0174258808123b21cdc0af85d704220e84996423b85ae03cc89f8e1b1c9a131c11d91f30bfa180c83b913d1cad08ee03187430e8e455439e90a3029e0534197800301fe4ce4724808523ba079499d8e3f01b6390c16f823b1c8947cea0491dd1c7d386e89f82d70c1213048f9935b1902105c7278e4b078612740268e1aa3e71ecc3da90a322360534008824ea27f10a422584511c9a392c1e284c1190244fc3d9801123e51ce60318e3903a24dec83c8e4b2f5611542258e571c9a154c1318c811c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x13342638e551c9e39440ef808115be104c88f4549839a057c71e435783a238f20c2c71527e1043e0188258802b007400a80c51d8e352200ac0151c9a043c0868548802b061472c835700560094005801501b6037408a8e41021638ec03e80b70c12130471e81cf254a504a0c2c0150cbe002c085810d021e061472485b71c9e17f493c858f1c9916de31f914a8b1f0d5c01580250016005406d80dd030a392408a8e41021638ec05b84b92b623a2cb8043578056005408a8e41021e043401990bb1cae0d5c7268d3321410d5e01580250016005406d81851c92045472083571cb25e3c7228e47075e58da1abc02b022a390400a90bb1cae043c0868bf30cbd005600a81851c920454720810b021e2b7c2768e511cb2131c26484c51c9a163c1ab8d491c762b7c72884c51c9e132472a8575098e396471e80e51c8a16dc12a86228b6f390456f8e51098e39343048b1286af5e3c722926d1c8d0056bab84af018e061472481151c82017c0858e3b00fa02dc38091490e06446c8a387c30b6e396442184cd098a39347288609219200541ab978f1c8a5e7c18650c9895e5e5c2084843821638ec03e80b7095e0454720805f0e061f0c32085b7895e135426b84d11c9a39544218e4e830b0454720805f021638ec03e80b703b2061427685b7095e135426b84d10e06393472a8e4f0f86210e2ba88428b6f043c086951b0b6d42ee00582631c8a5e9c6a445b78cbe0612276c0250056002c06e8adf01b6132c7284185821638ec08a8e41004a00ac0058e59030a037456f80db1ca2131c26484c51c9a3954727857526b6593c2db41859cb2042c71d81d9022a390402f807d016e42ec0c291d922921fdc8a3815309da393464093591c9610a4b658d4889db042c71d81d900660094015800b0a8a395472986c30b6e4d5c2b885751ca2393c93584ed210542ee34a810f021a19ea0c2c10d0216130c2608e552176393205bc0b7058a0456018912e816f39041678e4305aa3924864835d006600ac012801d2b6a00c405b8e550a3e53442a38114816f39041678e4305ae396431f8e4f05aa3924864835d1c760d2c0128e3d2382394405d80b701f2174c2ba818528ae1c92864ce4105923914005802b058a477c16a8e49004a036c1678e43006243241828394a3bf390416a8e49058a002c1cf82d71cb2134472784d51c9a0f2426b8e55059e390c16a8e49017603e41a5835d1c7615d40c287250f8611928e0c2d71cb2002c26591c0a33f08a43214cbd896e13647279779197a0f1caa7516f83aa41628a1c4b705b24522890ce4d0852394cbd6905ca21f1f3c82e4e659c9639341e284b300c202242148adf0016133c7328e591c7a443c03180f12f4e46e48de82df1c82390c724860903a65d64bd1510f89b2115a732c4cf09b2002c17097a708ad2ad655a90829b8b17cc699c44d1a9132f656f84d91c9e5de425884e295eb135400582e115e9314604084b515be135471e800b02be1bf472482ed0daa391457ad37b2f4d1b560af805f0102075425a85d715be002c16486d50e06448488f81a10ff65c6471d4ab58ae216c24a0c2ed0e7b03c48cf42559c7a115407a807702b20cb472a81d50016018c9bd89591cb2130c03992891c9644ec71f85fd04aa390410b82d70e7a39344199071210e0b7c2e4824f1c921d1c361926e8e7b38f40ac832d1caa07544a0933f0e7925064a0835684ab03d422a825492b30b848b74941a2863202319c2d304e90cb672980f3099207347268e3d00c6002c1968e5726f610d406d89411c8a0394319978705d60b9c7248e411c86074c1d1823b0c0a21543a3873724c60842319ce451cae03cc7268e5920f2477471f82650c65250603184c901e6002c72b937b01b639348dc82e11c823994311823b15e90cb607984c9039a393471e8063001644ec71f832d1c8a46f49448e4326f6392c06d91b9248e0f1421682e11c82392472c81d312b2469439ed7ab1c710cb683c913b01e613240e68e4d00c6002c72583c5085a1cf4727808901b6391cb8d8e3d01ca0bbc71f97b51c72074442c84c11cb20bac1738e411c860af412f832c90b34874207473d839a3934725842d2e3638f407280f3010212e472397b51c7207444e4432d851a2ad20e6c1cd00420cb472b908d0797008441a8e452e3638f407283d51c9e02041e78e4b1ca2129cbbc84b11ca6175c21b84e312821f2c9f48802865b07341ea83cf1c960cb425397791ca210e4660432d839a03cc6e241cd89a638f4b3b85451ca638e40e68e410c3a186472c8e5726f61ce419683cb1ca10cb625b832c8e73002c16282cd0e710f2e079907923ba17da196c1d100ba2b7c2eb843d2cfa13a20e6c4d30a8a38e429e96770bfa38f400581cd1ca20f2c56f873d1cae18448508e5905ae5b748a7832d1c763924843835b221e01ca39ec3cb039a39442698e3d00164dec11d832d058a0b2439cd7a71c890cb6b3b85fd0a8a38e40e8832d1c922b7c45d96dd1c861cf471d43cb839a394471e85451c72074429e96770bfa018c00584b709623964727913324f2022472b823b065a392492282ed290a0e7c72383b12b6a42640358344865b0cbca038c50847709841318e3f211639120e6ce3d09a6151471c81d12cee17f4031800b01e602c472c97871c924dec19780db029e0b9c38b8e430297) (ReplayFast.packedGroup 6 0x38f4031800b01e246f4bd391b91c860b7c720807f043a4694724805f047638e40e9844b065e39441298adf22c6450a0e6d37b0016073472082291c8a03c48dc4229839a3904bce8e3d045239548988e4903a60e8c16e8e51096e095216ec0f3089601dc0ac832c84ab394445b88b3222908a69bd87391c7a08a48988e488453130c36188470cb21eec3b141cda6f61ce471e81cd1caa075412a8e4905ba3914bc58229108d0b760e68e5504aa39243618e3d03aa130c9bd873900c6002c07891bd1c86215445d874715be1fdc728844b236e140a12ac4c30162395c9bd8e3d00165e2472282df2f4d0736bc180b11cae4dec39c81cd1c8a5e2c114817b1c724e8c25b8e511ca6112c2a4422980be4dec031800d0ece1d8c8b192a3049e502472782151c7e0f540258036839b4dec39c8063001603c48de97a71c860b7c72481cd065e391c16e8e38839b21543a387910e861ef4078800d001608a412a8745039a0e3a12ac3a110aa1d0c8aa821d06fa464414583088453003400583bf071a073671d834b0f0615c42c18e4f097a5e4c232417b9c7a00344238e491c8e05a48b340b7859212cc21986052f321f3c8a39163246902ce0598e3d03a20b2402f80b11cae5e2c21e90591caa16dc2a440b39c7a0744164805f2f1602c472b80b31ca610f40af967d2f3102c60588e5105c638e40bd8e59016e3934226861122664c3401a83cb1c9e4d0472a8e4118a2394a05bc0b71c8a5c6c0588e5115be38f41718e391ca6003e25981d102be10c40e6800f139105ee05b8e452e3602c47288adf1c7a0b8c71c81d100ba12dc0bd8e4d1ca6057cb3e9774839b057c218822882f702c472884b70c9e02dc722971b15be0b8c71c844d02f639040e6807f010201f47218e4f1c764c342fe914f22d239220e6c44d05c638e40e68e550a92394a0e6c0b11ca22b7c25b82e31c72017405b8e452e3638f40e887030ff6193c0bd8e410ba6139c23e81cd156a393a0e6c0b71c8a02c472882e31c7238f436a8e5282f718648cf8258816f4dec0bd80b71cb105ee0588e511c7a002c57a83311c9a05ec72740b7a512392c0788e3d26f602c4728825500e60eec0108e530bae10dc05b8e4d039a5ea42f28356816f02c47288e53086e12dc56f8e3d05c638e40e8840b02f60f1442c80b70aa509569448e4b0162394471e844d1c9a44840bd8e551cca393a05bce4f099e1ce2058c2e301e611541dd832d0162391412a855281630ebc31480b71cb20b8c22a80f3077601cc01097a901610ebeb8d978b0c5202dc72c845505c638e471e80f307760cb472a84c303a23934846801f009a48747258c81078a3904bca841684ab131c22a82552ee620d21abcaf3210e3902198c4d105c25e9a172ce3d0bae394a171ce4705bb0034005816902ad08a60e88858830b12cc21591fa82a338f425984d71caa5e5c2e997988297393472082c900c22b7c257978d2f42396208ace452f16095c11182291c7e390c087c26522b502c60588e40816f02dc0798d48816f395c7238d49211a115403b80212f6a0564899832d0aa502b61e78b4a802b03d44ac400d8066005471c84131c9a210471d800d095e12fc25c84b31caa393c728858308f6364c71e84f31ca6057c1968d48801b38f4056810f1cb210540068e55030a005471c80b701f20744699410f801a39540568185002a38e405b80f9003a00ac005810f1c8a38f40e88d492f4e03c426791291c9e0564040911e821f104c726810f1c8218240068e55015a061400a8e39016e5e3c1ab8842815b043c72084131c9a005471c80b7022a02b416e8e590c12453c72482df05ca3914721978f23e62154728874b0f6e4d6c6408e4f20e6392a056c0d9021e39040068e550826393400a8e3901f202b456f978b1ca2391438082e105b6054472c8e430e2e18240a542dd821e390400a8e39016e03e417682e71c92390c0ee832f239504560878e41001a39544208e3b002a38e405b80f90b06393c040811505ba39641768e4903ba46ea16ec8411c76003472a85831c9e15c40878e4108263934304935c822b03640068e55002a38e407c80ad15be5e2c7288e450e02054438887bd075d043e08a810f05c6390c03f80b705ba3914bc580151c720ba472481dd01f2007488f81591a920cc403a43af908238ec2098e4d0ae2160ca468e4e830b0094015800b01ba2b7c06d84c91ca100360068e41002a104c2d288411c76044c018945f04b1003600a8e39001a0cbc1d78e48801b2c4c72284131c9a13b472c8609030a005471c81df016e03e42c7800d0db50ebe5898e45082639342768e590c12061400583af1c8d061600a8e3901f20b6c16f8e431c920cbc0c2890c89db105471e8b131c8a0b8427680151c72077c05b80f9223e1b6cb88832f1a9225047244b13802a38e40ef80b701f25e2c71e8b131cb21054699d7b3223d2c4ebc580151c72077c2098e4d016e1824bc78843a54a43d420b4841802a05dcb6184132c29163e2098e4d002a38e407c80250056002c06e8adf01b6394426484c51caa210472743af875e0e72209cd490b1e107c2098015006600740e68073018e429c28f854e8e2b5c0c3214413802a104a380c0151c720094015800b248e03d472491b9065e39022c7cd490066163c21385b7888e37122c7c0151c7202dc07c84af09a6)) (q (ReplayFast.packedGroup 6 0x213c3b887870f3e2bd48bb4b4b8b4a173496081772e712c4e346837f06261a0435888110d7a1b2486f877d0f2e1e342d492ef15eb59c4903969495e74b2c9674adf8b32550255dc563259d2ae684c8340956b166cabc4a3783a2082a4eac161207927260b0920a938f04840928a6c92eb45cc1958121024a296a175c3010bf24f5c02882af05d525be36892048c27184cb7d4959a1fa21243c387eb2c360d424a0c4bd2f5d243636893de9177291c546837f14d502be2b587e10fca1eb439a840f017202bc10544bf897e1744207972f0ad5211e841884708ad216635f85e690ab0dec1c38c9085f703941d1834d05f5211e262847a908712ec2e885b09083058481e911d241520d60e3804f0389204e02a805103911eee0408e908f6f087492782728f6b0424a7e47918b7e179426385528edb0db41408195005254723b1d2db21fd1d4e08281988e97013ca944747809e029a3a2cc0918891d0ead58ce08e7b191c16084d128011ce62de8c148e47156495947019b5236b412f8daa8dc3012c03a46d585020db416046598d0241ba324c3750389187628e84230aa117de35f97148b6f00cc010813c8b1f163c09181251475163e5498121179115262a48a8f02422f0a2a4c123024a28da276c4f309591196368937e883b27dc70f411580ce045220bd4251b5d105618996ce8827168409394150a611046325808d0b460a8a1e5c29f22720c921dfc64f0c850eee871881887634274acf43af850e579a1c7cf57104209d41c6c72303050d5e1bf8bb6866304bc993432d8502191a185c3b107390c06238864685d7029407790c685cb5d1c2d0859d1a010b8e07780a485bb034cb3d42ab820a25ba130c9c713a60dfc1c389d484ab039c92e425380a659fa006c00d0cbd094607682ab269d09362358640839b12849b3417b82da0cfa0a8c0c5225d052e197824c822b088c3a940b7854e0c22059c5d30b6902c61758648801b1344323400b9a9202cc2fe80b700160734722400b816e02cc2fe800d1c9a045472c80b11cae4dec031800b02963944265907901b6392c17582e7085e0f147208e4304c6484442a414b816e02cc2fe800d1c9a045472c80b11cae4dec031800b096610cc0a582eb01b613440a88e4f0f9e0f24bac40b7816602c472b80f11c8a03cc728800d1c9a10cc25985fd05ca5734bcc40b3801a39340588e5726f602cc720817b018a031c07880f32176391472882e5016d05ee0068e4d0162395c0598e410c0a045472c937b1c7a018c005814b02f639120a5ce41001a045472c937b00c6002c12880db0996052c72842518162395c131800d1c9a181408a8e591c7a0b9c1768e431c92094442a41cd801a393408a8e590162395c9bd8e3d00c6002c0bdc01505c20cc41868e5101b6393c1d08adf096610cc26b83c91caa10440ea85d30f66451c39b87cf0422138c0ac9349009a44a2059c1152df63962006c1151cb20734006817b1c7e02cc7208ab9198502ce0588e57022a396457a8e45039a05ec71f82651c7a02cc3e986e1108e3924bc582c9227a0c020bdc00d0162395c08a8e5915ea39140e680f31ca20314bc58e3d00964d7c720805f0592098c05987d30dc2211c0bd8e491c720744886930d00ea393c0ac84b12cf902ce00680b11cae045472c8af51c8a07340798e512f16135471e8253084e10a470d905d2f0900360588e57022a396457a8e45039a03cc728978b26f6018c00685fd0c3a3904164826301661d9c3b691630faa093c10a82171c7e012c01b8253879e0f547258e4f0872461a059c1151cb22bd472280b11cae18747208263039a03cc7288e3d02f638e472985d70165073608a8e5915ea391426a80b11cae4dec71e80630016036c16282eb05ce0bb47208e431c92098c10e81cd0bfa093c128d1630ece211a0e6ce3d022a39641768e4903a60b9c721807f15ea39140588e5705d63904131805f058a5e2c0e68e51108e1d9c3b191631006470c25a832f2f0904560588e5726f6018c00681150bfa180c3008e411c9a07347288adf096e094471f804b04464d7c01b80c507860f3c1ea823b1c96393c214968e84a302c472b81150c0239343018e410bfa09440628ab904ad09460588e57022a17f43008e4d039a394425b8adf0c06390412e8e4305a64dec71e800b047610a42238e4b1ca6175c2748cbd0fa6133437091b91c8a099489f423b80e64cbcbb941cd81e64cb208ac0b11cae04540e68e5120f2394c11d8e4104a238fc130897484a3073472881151c9a13040588e5720f2392c21783c508221ed488d823b1c820b5c12880f3102639141298e4310aa46947238e39065e392416f873c84a303cc0588e5704a24fc413182611c86391471f825385b60c2a11dc23b04ba390c0588e5728ca515472282bd1c7e09941468aba84770454058864f1b1508a683c85f6839b394c08a8e4d0162395c2198adf098238f4ae69774822b02c40e680c7022a3914114841d21165d9c2fb4229839a131c7288e3d09a639542e985e51a3d04560e684cd1c9e020471e84d31caa07542638e510ba62b7c25780c7059a045458e88b3083a139cbb39348822b0bbc06380d90162395c13182651c8238fc08a841d23b907360588e5726f6018c00681cd0452391413182651c8238fc0258223006e0f3c2f94229839a02c472b937b0e72) (q (ReplayFast.packedGroup 6 0x3f86691949f1559390e28d836d06ea575408b86290d7e0c8c209847d2ebe5b1c1b885352d4a101c1f988f9223a169491f8fe12bba19ec1cb8037062208b4321864f09f6487c6918c41196e34b41bf8e42a43f52ecb1c911917c5447628d92c1251e15327f0c36d0d7e0dd4191975f0d2a104c31e4bc38be209fc11796fb0c8523e635f836d06ea104c40dc3710681123633b855088275d7c28d869324d24bac84c91ef080e0fccaea92570c6a1534b3b855086471afc191931906ea0db41b8881b2306104c5d58bc914762ed45ec85570402315488e8be288270dc41b683750646206c47c86bf263211f427d848d082633fc666924f1545123664f8c8d249e29d2209cbc308260e5c81c837d155e493c66a4413891a137c2098a8097871aec54995e90402177c4028bc31a1523e635f93190d2611f428d86a90c6a460c27d88f9193e2c346828cff198a137c33d8d0b29160df41cb8c2904963f8247cd31911f232345408ccd024e08047b38cd491f31a4c35486350aae2a8c0938cad186e4e943b8877d1632349468f88f9186d206e35f93190d2611f428d8b9b18d6314c5319251024e19ec31a8c85062231fc57183270ede1dec3508bf486470db435f881b243e0c8c6358c830ab25a9463c521f86ea0db435f851b17c22f242ae8559176a2f64b5785b90bc64a3c2a9907d089217ca191c81b06ea0dc435f8323155a342465b81271a5a3d9c10096a51a450c8e1ba83710d7e487c2ac925d0646179ca75525d8b4a16e46568aa31a4a049c468c8d128790c8e18a851b0ae20dd41b683710d7e4b04aa28177251e153c3418323155e34ac59081270c5a4462191c3230bce2c62191d25d22fa53bc68b8827104a20c4093878720aa1e7c1918a74a4bb18a431685f5196608c4a56521f8a360dd41b88c9f1526342c90f8b0d24ba0df42d285b9287a33fc427879f21d54976aa2926ea43f1afc66285632d4a33fa40dc47d0ae20db41b8925d243e206c6848c9f18d6494418a86290d3e342ca708827104a20c4a77878720aa1e7c191481ba4ba1aec1ba836d1036320ca9d8a629037487c92e83751036334c9278aac9037487c92e847d06ea0db41b8828b062a5be49288a1d14ea18a431e8aaf29c217f41be94f10466531c40d84c327d50c8e18a9695064649b60d1967086470c541be9695231e50f40ed8322a43f497490f926d06ea0db41b885f504620ab4a1b86430c9e30a4b7c8aaf14ea298c34294e8a4db487c92e837506da18dc93696f91a1631ac586926f9a0a568c614526d955e28745548a632b46293a90fd25d0d760dd41b6837119062ab46848cb7024e104c9ce917707ba487c3b78d2d0bf24dac76b905506fa5ab292ecbe106da0dc492e85a517362eac5f1926386fa531a92ec36d06ea146c9608177251e153c341869d104e1e1c5cd8be324b320845c4525397322ea4a1e8bdca4a317d49829310a43f1afc1ee84930bf2487c005524f87c2104a926c2011ecd48fe0699428a46b42842a85221a51e153a90ec37106da0dd435f92c11dae4a3c70e8553088a111c55c8172a42b05dc96f5211870e2062902c131027200da899c1cf2265052e16a814a801f039c00751fb81ce5dd28f9c59325a511b6236974a87830db41e051df81be5c328eac373299545963589164a397168495d51c3897250ea72cc0f51cb1185e2598616860f03d418350b582ca42d289bc165226d4706262930e9243068c4904023805e008a8ddc5131eb5067e0f1819ea37303bcb9245738d6a15ca8dbc6b12a65469603195988c4f146c3134673885619ca8cfc36f2d65464634092b6a30f0f54aad51858cfe548a8c1c6bf2d4945963409612a2c705748ea40238036008a8adc593270d453e2d0953ca287516ca35513f8c82191c26a9474a27b19f43408bd2a273110c91050f980aa43e2899c0df2eb5387609e814100ae4c4a698c4c51a61383607092f2875b0eb492649f782be4852217c42f2eed107620e89f7086210b4708441d883a383421b8e1ca26344ec810512185d2096a391c5992b9e1c8a88ecbc31009446e3bf8334a22b4c7c9ed510d906e4574b2650f58f0e5932876c68f11dd438e2d496da8c3f1a4430f86252193478c2fa50bb8c9e52ea84ec2011cf111963688373264a1192430c50910c215e4843c1172c01417e33e94aea0b34614b384ec7824e5ba2748c1270b4206ca745c5eb20f205b2732cd1b02fa2aba68ecd1d02fa2ac272cc4cb0a051d0612f87409caf1a542a8484583aa074c4224e55a37a3e5a729cca3024e29e2728d6bb08ee036c727c5c518290a9604685a320be0a92726c6931bba19ea725c10d06413926325973a9c8f191c32082e70cbd391603f91649c8759648064e41a5424daa71fd74f24e538f62a881032c7538ee143822e9c730c541944e1f9f920d347e74e1ba1da0cd26e2c6891b5b19f48c14dab8d6a0c6c40f4da98a364b726a4c8070c150e363ec86812c7e207a191c3232d2a03f41c645cd8d021ac4408883f2a961e5c2e883a68b9751342e585cd27c90e369179695071a4cca699c685062a45cc57987730ede17443754cc3807e0f8cb8580908ccb19949d98642997b0df4a4b92cf298e20c42e68bc299230c543588537022e3d9c2ea90de9903159c9674c5186fa1a145a590e5298e213c2ea8bc38f3e59c257ac98d1092) (ReplayFast.packedGroup 6 0x2124866915d0e5a26dc63d8b4914ca2e74ad08c6c936f26dc1be911dad3e5a524dbc9b722ee2eb288bc37506da4a3c881c51b0a9d41665588be5190e3434734c6b51c39336635a91809747166c2d18aa297031e1c1aa4b7f81be024a5a5ca3d0cb228fa555cb4b16252a1e2ce8a870d121a7441387871556299c4528a7895571674410957114a92a1e5208a5318ba290a542ca8517ee1d1448b4a85950a20844528cba950b321c5a4956714c9223ea4b959d17f1220e1bd964c8cb3525c2ce8a2d197a28ba236c37d06f6294a209c37506da104c349851b2d5e16e4910441386da0dd4236832306e2220c5cd837106da0dd4191846d11061afc2098659111e31bc340837506da1afc209974d06461ac435e879f06e2312c6348201278e2fb2447c88318a61afc20988830cb25d3428d888f024e560c358866d18ca31f41938201294a1ddc8c281b902ee200424793bf0b11223e09386810d7a20e43bc87dd06564e44a9546598d025d345338a55111e297c358883720aa1dec5208313290e4c0c1bf90c3141e16ac2d686592366092cab948838d7e1ad42098a852aca2a1c51f8a39110628d4517837d0cfe3b5c8d9906f106e20e43be8849040a45743ee8a2b0636521c34694fb209a0cdc2d585d105a604044ae4a878d6a2a1c5e486b51cd21e5c5ec82012ce22f8a543cba317522e94543931917412a1e73487fd0cfe0f8426f85572602177c0d693d0950b1ad42098681062a2aac98c8a87273e20dc35e90df0ef645743cf8a8521a6416464f4a85950e0c545428b7f17022a9c5268a1b231e097c8614b818aae2a0c5898a4496ff29a42ab8a70950f2a1c66c8a8495574c6418a86810d6a146c84c9103150a2a1c41b86bd1072437c3bd915d0f3e20045558a6b14f229a45388a432af20e1c2d28b8095572dfc5108a530c6a3b2c5554b7f950e15c4b55967102ee481c2c496750b4a29345bf9579148d2a165428a9714da2a44524859b1625440e18a86810d6a434c66c88370d7a20e486f915d0f3e200482c8c9317fe394c6448c9d21eb20840d18c54a0b33f845e181a32d553f86b38976f074d11b634986bf08da1aa276bc67f102239a42cc8a389cd70804b384e439bc20df4ba64daf8d025bca236c36d06ea36bc9f7846d0d26146c6ab85c52dfa4a3c6e592349aaf146c6ab4e1d8b42049c9c44dafa7de1a4c35f91031b5e42626f0d7490b4216645384dbf9a1616646924daf8a365bf4238928f1b5e1542645cbe1155a3f8465b8d2d1906322c6844dafa4be11242524c8b824e3d9a62ed2a92d552f0e6818201152d2e4e2619142951b416496748d98d1a0e1ca63869d0b4a209c960878711b12a2eb688e9093e7299c637914f190d27661bf8bf4932b538c3a8c75114b604944ca4751824e04844ec43238ea20c8c1ba836d06e21afc54689f318a62f0c5458b9318ba296409395512d4a31825e1c6bf1786322c675cc6b19bf298c0938b9a991731e46428a632aa22e6a4f9ca8d06da0dc41ba8751064627cc65c8c8b070e324c5d18a6b1702049c2d283bb877645da645c37519160fdc1754c8b8ea20db41b88375072e27cc5468cb9070e1afc5e18cdf27de11b418d851b084e33ac6454d57a23a161a675c6930a9615442d281491319337e1b886bf0d2a539ca388c8b8682322c80649f386da0dd454689f30ae20dec5c085a515ea16e466f8d2495eb0dec18d8af5290d337e1b68375151a0dec4f98b810b4a1d441458cdf290e2124425884f0ee21dfc3cf89de99bf342c5578201024e537a5c0c51b2582161c0bb928f1046153c2a9823107aa13348538a338bf211142fa49f3951a0dec1b6837506462e0466f8bc1146627cc10085a5278e4b043cb817721e9337e1b8836d06ea0c8c5468b8106f60e5c28d86bf08da337c2d28587223a0fdc98c95450bf20d045658bdf28aa4c8a66fcbe3213a28ea5c0c6bf177a2f0c5ec4a8d97120db45fa8c4306e2301c1b8836d06ea0c8c3a88cdf151a146c52782012e7205dcb7e4a8d98422ff460c8b81148e2a345f54cdf8d7e337cb528c1c99bf1afc61b8bc388da4a0c2dc85e309e64472546c12724991b6e25886da9517337c5468bc118ca3084093831306f60c9c3b7877122ba1e5c45283a702ee0804b578cea93e7521c84e884917761e1c46c96ae93bf0c4ca9f837f2cea50841d390c3064e51b4072825f134f0b2438bd1410e2d265e093955091f311c446ac51b2baa4baa45dc69323de45d42a847518646146c2b8837506da1afcbaf841326260fcc200899725d604c446a95d5042a08fcb5b911d291218a447c85a504fe269c2a38165220a0db41b8839706ea22ec6f98dbf13de0a2c4ef8de5056e27cc376875104ea39aa4f9cdaf1b36477c6ab49ef85aa0b447e449df93be000c6d78d9b1bc2074c1a6911693bf457c6f048bb95162a3445d944c934f5adc13f8643015a154472b86771785265e35f836d06ea5d7c9898401080e104c191837125f65a9470e8ed7020616941a1899700ea105a4cbc9df139627cc4cb909d13dd0c8e35f83231c865adcb5f88d5134e4c4a46ac51b2d8e4bacb5288d52409269e1918e43134e4becbaf8371067e4f746d749a7880e5d7c1ba83710d7e4bec09e96a5020e17d4bb082b328aa0cfc9ee8915134d390e1918e4325f5487e5758cac93c7280c4f18201133d)))) (q (q (ReplayFast.packedGroup 6 0x29945558a508b9b28f48928bac85cb1a0451e8bad040234f20d8c0f90d2a1a0c209837106da0dd4191828b0baa06c4a5a866110be0b942e68e43111d0b961728a7714ca2c4c52845cd8d6217342cc85592559173652d8a6d18a2173242fc6b10b3a204441b879722ba217c44786c90b4a4b040bb8a85122e4ab42ac8c4a911f1ac46048c8f2559217e358859d10221e5c8928e6b1812323c44746618d6252d4330885f224a3024647865890bf28f45a58559146919865d686590ab22e922eac37106da0dd4191841301f21a0c34a81b10d6252d414585d517b62ea451c8bc517ae2e6447088e3170e2bac2d095a30d92441c8d9906f09860b340ea81fd20c5175607c837108260db41ba83230d061a540d886b1292a175452f90d318d1175607c836d292a0dc4209837506461a0c34a81b10d6217548698aa50c8b2a8452695a31435175607c837108260db41ba83230d061a540d88d0119fa3094ad18b08836306c43308bdc83634164a5a81b10d6a27cc5cf41b1836229e45d78897194506c60d88a3f15be2a5a0d8c59d04024ab48d985592edd03e6209837106da0dd4191851b01f216242d281b10baa4164a5a864517ba28fc5d78b9f179a167410086b52bbd19163228661954e31f47348d028c8b27cc35a86450b3a20443cb8897194631bc5e18fe08c8b299c54b86b50b3215649cf88ed230117560d8851b01f21624209837106da0dd419186450baa281c97d81170cc2217c5538a3f14ce268c18a846d21e5217e33e85a510be2f745cf89c50b3a1ad42b38f8a90bf217c63e91770ee21e5c1d389b786f630ea42fc59d296e159ca7989dc8cc329e46588baf13ce16742b394b68bab0dc41b683750646104c07c878f0a3616240d8864525d604c409c923f0a6a045cb3f93632136175453c8cb1175e315c2ce94f28bab0dd41b68661154e28fc5338a530d6a45dc23683150d12437c3b893ad0baa4cd2330c67d06da19845ee8b9f171a167410087fd8d6a0dec8d9466186da198463e949518761ad48bb837b21be1dbc3b8915d0f2e59340d383a68cc30dc42ce82012b0606e404582bd05de566c1a08d3a8c8b2ac46938be5190e17662ce81ff862a1ad4b1092fa8363146c07c85890b4a104c1b8836d06ea0c8c2b8828b03fe176432281b10cc21b6c3fe8b8b19222fda3fec5a521391b6e36d8a648cc316942b88bdb18f62bd461c41b18d62146c2c485a508260dc41b6837506460a2c5ce837d0cc206c440886c90ffa1a3452893db187106c63c7851b0bb20db41ba832308260dc414585890b4a1ac45ce853525f6045c2b88ce9094206c42ce86db947a2bd452841b197b62a947b381a7036239c2330c6610d0243945ed9115147919166578b49175a1a043588a770b3a2034866950725f517661b8836d06ea104c64541ff8d620dc41ba83230cfa07fc3228de1101a43343ed85d929561b6c3148c9f175629d409385311c720f7411885fa8bb30dc40ff86450bb2156464f464583fe191436dc36d06e2314a322d56f0bb207fc07c837106ea0c8c32285630db60c5442f89538b3a55b41fa8a6890bf1ac419190de8db7146c2c485a5145e167441f838716f919160ff837110be2eaa2ecc371195a07fe0ff8bd903fe1ac428d80f90b1216941b6837506461764a1e837d109220fc76b95650b3a28d41fa8a310ac632f22ecca2d0b3a20fc1bf8b7a83ff0db41ba81ff0bb216742cd859918a2296c52c83f514ae158cab88a408bb307fc28d80f90b1216941ba85d9287a0df418a82d124c6212442787710f3e0c9c1d381170a4e068c97d8a908bb30db463c41ff8a360db407c85890646169441f81b586fa276207cc37106da0dd41918177222e16940a389b70cfa03e435881b510221ff442481ff18da1764aa592fb18d6156463c45d9a4a628b49ed855925f62e520ffc323136e19f41b8836d06ea03e43588177222e16940a381b5102221242ec81ff24a619642ac92fb1749176653894970ab24bec53641ff86e20db41918375222e051c4db80f902ee16942c181b503fe19f435888111092254c34292fb2af6193c2ac8c4b0c8a4ad20ffc6b1189e0c5486986da836b0dc41b6837503fe16742d085d9036a1b6e97d8c9c8bb34bec5e241b585a206d20ffc1ff1472297c53882d1a87a4634b5541ff83fe4bec6f041ff8b3207fc97d8a3483ff31440dad2fb2e9903e61b68375222e051c07c81b5154e166497d8a96836b16742d092fb1a0503e61ba836d222e051c20980f9173e31f497d89f281f326dc33e836d06ea445c2e2819701f2160c0a385a5251e05dc209837106461ad441b915d036a2ebc95a891705a224fc6588a790cfa20e439688110ffa4bec651977f1ca63a44ace8ec50bb23c8c0e981ff0db506d619189b70cfa0db41ba86b510221ff488b81470b4a06d45ee8a3f27b6156497d8bcc836b1ad4191836d06ea26dc9cf82310cfa20dc8ae8177122e4ad41378315222e051c97d846d0cfa20e4396837521a62f0c0da959b01160bbc15e49b786ea0db488b814702ee104c1b88323136e2ac46938be51976321c100859d0d021ad441c872d25f63a4468649b786da0dd488b81470b4a05dc209837106460a2c4db4c6d86fa1ac441b86c922ba19a4b4a49b7a5f626da5cecc7b169229945ce82011b5d26de35894b505ca204440688371072) (q (ReplayFast.packedGroup 6 0x5240b683750d7e0b9694a93b527d9080e0ac80d3040647dc38990a30e6a0b9417d816b1aba0ac415c8de30432372217dc00b05620ae477e82191dd50b96172820303ae03fc02e807d02b20c640b58edd05f60394105431986ea357445682b92372389c6e4897f1c250bee03e817706ea143445682b923723c8c775897f1e350b960f8816b00160adc78141f19aba0adc6f7411d823202c40ac85c906da0dc4145811d03e206940e7913325161cd401d871323ee080e101816702d63642101cec502d235e20f8c5bf0b820d04b7a83971f4607c410181691b6d080e04581770a1a056479a816d23ee471403180f322761c441a68f810dde3e3437c8e5483e305ac6db4163a182535208ec159023a05641ba828b02a63e740d281cf251600e401d81451e110466058837506da0dc414592eb023245d40b28dfc823349a435f85e725d6051c2e4811902d63dc493485c925d61afc2f3811902d646e475192eb02d605642e4811d9e8e47dc389873522663e7208dc387148504668dc85130d7e05cc08e81190a2601a42a183cf0cf604c40ac839702364814882936302c639847558e970f6e3a3a0b1cd9123ee1c4c39a91331f463e343db8f88823b051c6d2411b805a0c8208cc8bb068102c61ba86bf016246ec9759269027a041408c82030bd50466058837502c60dc497591bb027a1afc2f381190a86577208cd2690bd646e428988bb06864dd2058c16301a60dd41b686bf0516050442c85c10b7e066c05880650a8a04647678f1f00fa01842f5850d1dba22b415882b9056e46e40e78f231dfa3bac7818f1b09720f241638219008a03940bc875882330db41ba819b05ca0bec0be8f7700c20db41ba82e505f605f442d819b02820dc435f85eb0a1a22b415882b9056e03bc06d82c51ebe3de47b58f691ec203940208219023607c408c87ba8237018408d89bb137a07cc08e87ba82370184093811b13c207cc3dd42fb8a9227d409389be81630db41b8839710b217042df81630d7e02c42f542e585ca1d444dc40b186da034c1ba819b0282143404188ad05620ae415b91b901de0c6406d80b105f60c8c7af8f311eea3da47b08f6b1eca056c12f9270864701f40d180fd1e6a3e8c7d88f811f2e3eac7c4805d078e0104197825f0dbd0bee76e8ecf1e223bac77e8f031dee097c17d43198282018c4408d7885cb04840918b94840741d46d241f58b2e06cc3958727219a4354a4c416386ea0db41b88163147e28b4517837d072e0cfc806416386da0dc41cb836d01a60dd442c86bf06e2104c4cf828b0bd6058c289853523764bac83a8117027a07d48bb877910624b3c1018a770d265772101c37d1c1107d652a91db1c11058e2e0819b0b4a05040b182e514ba2954446974514b61d442e681f5040614242968f111d9e47cc2a287df07023c7c3bc84b9064e0c5c71883190f750b962ea837d05ca0c8cb7a8e090bb303ccbcd41639f463b740b1837d138d058e52e974514b61d442e685090a5a05240b145d594de29b44e381b08b9b29543a88ec51e223b3c1bf8c0488272a7c533831508262a5c28991bb25d6045c09e8327020e1de4418867b0d061a4c34e8ab08b97144c83e8534882726ac0d841a781ca069a191ca9d01f22a540d88a6485cb1a1434e88270ee225d41729745132a296a172c6850d3a20c43cf88270f0e1dc418a837d22ee31745469263231e0d3cafa81250a9205fc10185af059a08644498e4483ff0e9c3cb87990ee220a496441b1a82a37c20d3c351069e05fc10c924281f303e4b72812302422f2a07cc9fb1342049c4e140d38d7e5a941b8836d06ea104c191851b051603e43418695072e06c417280d30d62069c0ff85d50b9a17645208a6106fe588c85785cb14b218ac1fa8a568bb3324465e45cd8d6219f41cb93bd0b9a5d7cb3245d58cfa19642b185d50b9a0dfc1be8b7a8bab5d7c51841ff834e034c358828b06e20db41ba8323082603e40d882e50cfa1a0c28d81ff145e2e3c5be859d277a0e1c3648ba125f614d42d2921c83ff1ac428d81ff17ce29542ce962283ff07fc2ec8a4283ff1ac428d88d92c46158c4a941a781a60a2c1b8836d06ea0c8c20980f903620b9434a81ff034e32b20ffc0d305160dc41b683750646104c07c81b105ca1a545eb8b99170e568c56441a7834e191452f41a7a92a2bac358851b034e2fc4b1190af2b2231820d3c1ff035e45dc7b3876f034e561a0d7c1af03565ce2069c28b06e20db41ba8323082603e40d882e50d2a1a0c0698bdd154e31f46588d21187652540ff837b2ad20fd4667862b223206bc95e40d386e20dd42ea8a7901a62eba2eac37106da0dd42b8851b0646104c07c868303620a2c17285d50cc2034c2368a6681a703e41b8836d06ea15c428d832308261a0c0d8828b05ca1754069859d03fe2fe4189890513a64bac29a81172baa04c409c91192cfe18a4b5b4661ad222e7a2eac67d072e175451f85cd175d17562ea8a7918ae302c2ce86b52c45175633e83970b9a299c52986b5062a588cab483f51506158c6be8a872982481c76a45cd840234fc89242e585ca2ac46938be51976321c622859d04021a043fe42e58ae230241728bdb18f632bc61c949515ea169496092eb02ee045c44442e598121ac41cb82e50b9a175453b8b490b3a0c546a690de8bab1ac42b891250db6) (ReplayFast.packedGroup 6 0xdf4525888b110e29445248685287a15842938509023e04a4424884b109e20543b887870fd61e7c19285772ce2463c1e681a683af049c611817d2e7106be61a8a53171a075c2cb817d22ee1dbc86a915d255e09bc2f385a50af6117c323417981a60dd41b683710d7e05e40d78bf903ae08e42f341d7822e4bac0eb42398b4a2e3418a8a53186a05f42cb96f522ee1dbc86a915d0af20d4495785070a1209bcbb79269117602b432141af82f205fc0698375035e2f8c18d823914422c5c0be88a50f12433419396d5022e4bac5874239955e0dec18d96f504061df47658d1b02fa22943c490cd064e5b5408b92eb0c6a341a101c31b0ee21e1c193964d022e05f49758658835f05e41b68c8482f31afcb20836d29065bd434983750d7e05e428992eb24d2179c8ba8551088a471c2df80ad2142041c19093630c8505e61b6817f0d2e02c42e480d3051605e41bf94870d1a39e4a10884901ca1dc43c381af063620844c690ef02be47dc38c87130fce1cd42b6820b07025b545e841afa90e213c3cf884b0efe21243b889df173505e60bf836d28860db41b8839702fe520cb7a869301a60dd435f81af02f205042fb816702d6066c3c885e70bd6080c5f78b7b17da5d1428482b90ede1f5c193852f06220f74224852c8407080c8bb876f0eee1dc482a90d522ba1f743cb86cb21ca5aac8c7868b186205f411c4203970a28ac0be8d9c835f080c0d78b8514562e0c0be85090b2e15e43f887ef0f1a213488e41af862a0ac45248c23035e05f4b4a86df8f161e343f7884f2a1e15e2158c127149d05e61b68371072e05fc06983750d7e3c4c2e0819b1d9205e45f78a4117da5d1428482b90f2a0e9c9b685eb115a0ac432342b9a0aa435436583bb0aed05e60bf80d306ea05e45258a2b22ee1dbc3bb877120aa43543ee87970d9643948c7868b0473292416685090b26523c2bb852f078e12143e0417986da0dc41cb80d306ea3c4c2e0819b1d9201f40bf86bf02fa2e1447f8f6722ee07f49b6876f0bd622b415882b9237241547878efb1dca3c343658ad3097a0f1c1698239043205e21a1c37506e21afc1a18025003250b40a2806500c605b49a2434390361b7c40d837106da0e5c032806306ea4bac0b8888106851b7e032806302e622f21a1c3432846098478246db82be3582330c17d19f2049c5e9465999f6049c5ea4645952e157454145d586fa3d9c1d387970f2a1ca482a90fd17a643fc51e45cd87aa35fa224c53d08924d2c850452d86ea154428f8413a6d617e2156c033004205120bfc37106da05fc23685d50d7e0dd4069841325d6045c145852d055a0c9c3b7877922ba20c432286590b9a29da32cc3270ef220c43b790d522fa29e4655817d0bce16942bc86672231191662b917d16911756189831517cd17366548cbb02fa302448b42ad8c521afc069817f24d256342fa82ad0bce5c74323452d8a5a29bc2ca958d14d514b62cb85a32b1a3252288d62f223111b61b88baa882749a428986932dea520c45d9175088a0f3c2a786352ced05fe0bf8858869b05f40938a8a841b197432041f5ad6e579a0bfc0b101a60dd41b683710b4a17040cd817f194e0504b5086bf041a312c5d28a6d13c205f418a8597024207d46508569064e437c644876f0eee4ed486a872d192615ec24581b683eb048435f96f5290607d40af85eb1ac63ae407984552f69083653a8c530a12164c106432382fa104a106cbab02fa08320bfc15901a60db42d280b106ea0dc4191817f10360d3452a8be7189a5d1462582b70d1a14243b7905521aa15dc36283bb88be193c320434d8b920d341dd8b7d18022ffc093859702fa1424209d5ed22ed0eee34b83870776326c4978ba512562ba42b6859702fa1f8c17288230a22143c11c82330dad0eee1c38381174e049c1dd43818b4205f428482e4869b046c5378a4314da14242c9868d21ca21243c387eb1eae0c642bb417f8b4a1afc19185c1072e066c2e491ef18a605fc1a68ca9193630045d38387024e219a1a6c59702fa3db4b2583870a122df4106c579024e4b843f6417f823629bc5218f6d1f320c6c0bf820d131a07c60f887348647302c53c8c57175e32ac6518e530a12164c0be857929661fb218cc45f05f709bc32342e5a24e593215bcbe712362e3a159c17d0b2e2562154d08307b21542139c37506da33aa058c6bf016217aa101cb7b1482049c5f641d7971a294c0938c2c823b32ac5d78ca31ca606c208cc11b23a102c6058836d01a60dd42fb819b023217241b883971eea3dc40ac83710d7e0a2c55c8da502d242340b58f311ebe00e402381dd1ce2143494541198d7e179c08e81d71d4602c408c81d706ea1afc172817302ea054cb7b41f18e2647da08dc46d023629e20ebc11d016205642e4820304e6075c85191f703e109ce2e480b1023a080c07e815906da0dc439a87330e261c7c8fb827303460aa40b483971aba3824158924b1bc50aa61ba86bf1b220b9473041d78b9202c408e820302b2075c0f8c273039e068c10580e503e205a473082b71e8509ce6db81691e69075e3ab8117023a170405881590b920dd435f814903ae05b415982e502ee0db41b8828b1d06143410580e51d3a0aa474b827323263aaa159c1d7022e05dc0ac85c905f63a0c286820b01ca3a7415482b31d2e086474342fb822e))) (q (ReplayFast.packedGroup 6 0x1564635400986ea0db4a718a5b040200220ffc1d901a60db41ba80b12aee0b3c05d83712a5e312a0ecc37106da314c1b68375059e02ec0ec81ff0ac65d7c52b41ff85a2209c3b881ff064d0b468278a4083ff0c4c52041d981a60db41ba80b12aee0b3c05d820105a2002600483a9232e1e5c334941880130db417e80092a321a146424009a96e08040ff82cb04ca0c5c34e8669064e1ddc3968801036606e495593db0bbe076425a84911c1a00241094317904e20bc3948771100206e418b85df0922084a17ec20103fe0b2ca5b836d05161a7cac48827105e1ca440081b303724f6c2ef81d9007a038425a8491123a442a168c36d0ac60b3c05d82fd21d61e5c3b882d085fb0db4baf82e5acca316a168d3a52ebe2fa2167c0bb0162034c1ba836d06e22f3c0d782cf17322e3c5cb82d1172a0b942b1975f17210b9610082e529822dea172cb7b06fe2e7a168c2010ab21ffc97e8b9e859f02c45ec80d317a20dc405d80b1035e034c1ba8bcf059e080423642cf82fa1ad433e90ff0ec61cac393872f0e5a1f6c86a88050f3a075c1678ba505a216a45d742d18bb615ec2ee85630902585a167ce6b2d220e9a0ebc5591be106be1ba8a3a834f41e491340bb834e02ec5c441a7822e4bac1b881a7193e0dc40698375034e049c53780b12efa06bc11885f50c521a7c41387d9271e36c20d7c37101a60dd40d3812714de02c4bbe81af22e61ddc3bc87dd106236c434f869d07ba075c34393b914e50ae6343862d0d3509ce0938c28834f069c093811725d602ec614421d8c6e17d210dcfc31fea097c7ec41a7822e02c41ba81a725d6086c5538559152d086e08b92eb035e034c1ba837d043615646998a17043a16a4547421d86fa50f4a26884f0f3e09948c7421b81620dd405d8a4c834f06bc18a867d0162034c1ba828b043a069c44e8aa706fa1a145469263259e16bc5798c5d039e209c41887870ae61e7c1a7821b231e0b1c0728e44834f0dd40d780d3016208740d38aae843b0c5444c889b15322a7c1be8a8d24c64b3c2d58c5d03ee081c413883101fa060c3c3879f225a0d3ca20918e840718f42fa41d783ae0dd454041d786ea18c450e41a78b52498a0bfc8ab074d02ee08b92eb017609ca0bcc11714aa2e3c09392eb189502ee058837106ea02ec08b817925d65df464f41798162034c1b8837501763294344817902fe29bc5178509286e1a7411888270fb24c5c2fc417f824e2eaa0bcc3710176353464f410fa0e6190205dc31b0d120a2c1bd810f209e530476a8827104a51b43c3877b0e2202ec826410f86f60c6c344811701620dd41b8828b25d605e43c3904d2c9a043c18d868906f605e43c3964d21de03f482687710d2e05840d1899902fe0cdc374877f10621e6434d83a501ca0b1c0d382fd0ece1d943b487090e3e1cdc9058921041645ac51a812d008254fa0d3c2652a7e28ea0bfc11702920d040b7417986f60c6c344877d0f2e209c8bc8335066e0e9c1d2946d01ca269a087c3a726fa1e640ae91f70efe1c4405dc33522aa0b3c10e82748163034c1ba836d05161724058817f02f25a840d381d706360dec15c811725d652d4224868905a2080c1e687710f0e54fc826964d043203f487784f1021e2bd4b7780bb071d043e1bd83cd0f0e593407e87712a7e413410c80410d120c6c08783811cf20b942b943818d7e05842f3812d0b4a1c144c6870f28d9043e1bd83cd0ee254fc3c3904d04321a2435f85270a1214a41c682e50bce1694a10944d01ca043a172c68906f6589c95e8e79098617fc9f542038d7e045c975844906f6080c54f8a970a4e1424732964105c9080e08b92eb05a20dec18d8203024e1df43cb882722f22c3a168c37b0d7e0b442a48a3f17aa0e045e645498c520dec2e483cd0f0e4134b26826f09e228d42ae8a310be6191c32183ed07ee14b6268847a89e30c6c34490ef02fa068c2a496271cf22e4c9be4449822e4bac1bd86bf08922f4c51e8bcb070359041c04449889234340938ab0889303e40ac94b506f60c6c34684492ce25ce473c87970f2a19843c39055153a41342b9826f0cc911261bd831b0b92179c2d294872842263442480e503a251b43c387132c9a1cd4330820a8573069c0bf81d706f60c6c35f836d016205e4069837505721124193876f0ee241543bd915d0f2e4134b2694791a3a1a347b39645290e59d48c784c305a6057cb34444997ca2f4c51e817d10421e344278343ac82521a15cc1a702fe075c1bd80d30d7e02c40bc834306ea0a2c15982d105722f8c1e687872c9a4dec1bd831b0bce17ac2d285c109e250f42ea9421131a0b14425884f01ca057c414877f0f3e47dc8bc8716879b1afc424964128790b46344837b0d36209c41285e70f0e41542d2964d287a28fc0be8bd485730a2c058817f034e075cadc82b38d120dec18d9381064e1dbc3bc87710ef6457441887972b8e59348bc83a7074a0b2487780ff02be039438b814c856316fc2f342398ede179c82a963083af06bc0bf81a710b216941b68c851736218ca4341af86da0dd408b92eb19d5069e0bf836d06ea034c0588179034e0db45fa41a78d7e5a840d7837d10b216940eb81a711a22944619859702fa1b7cb5541a786fa075c2e4811725d6069a0ebcb8514560acc5c541a7834e049c0eb8c2b03460b420d3c315296a) (q (ReplayFast.packedGroup 6 0x2b523b4c6770cf21894afc8d8a8ecf018c03281708ecb190432382e72e4519b68c283270cda19c4a6c47638c760fec2f94759ab2a53423abd5dd0a6643e23aac2230be91d461bd88ef27160ae23a2c04900e51cbe75281ad1f3d1c5e2668ddc8df3348ca758cfe8bbf08ec0a885f487cb002416141518096088c2ef8150830b123c01f842b078a0614b9383e48dbf01ec0408e6c8aff15fc26783d88db32ddc17a8cb88d970db41b046698a3214e2330c38718a5177e2ef863728a91966902853887cf14a402183e68caf00cca4446198cf618362918521006d17fe2ac8b0c8bbf177c2f945efa31620ea2efc45323c651542238d8a89d312dc274411da4c2036408e45db8c7607622ecc6cd2d4916d61068e468ae74daca6a85f88adb0cb426892b88a93166cab5452f8d621ad464344f184fe190a249c36d05020afa236c6810b42049ca2944498c761ab21e6cba315121674673423b889a5ea430c80350476031412b414b83ba0cbca03814a86b7021ca3b411b83ca0d6c6e541198232046c533438f86d60d821a6d04f20ae53ea179c55d0ab22d3a15bc6b1260505460a880728363163c4cf8127138106be771800a82ff0e5cada9314825342948fb411d81ea140a069d1c3237e248a05dc581028e14da05ac4a910ba1292058c4d127fd024e2fa83f70c790026004837501262ab4058800901a6024c08e81af06da02d463d80bb0ada045c23640bb9a2205f40938548816b002406980931a3202d40be80090126425205ac1af016a049c08e8201016200241ba80d3012655f4340836d1d221cac393872f219a1f6c86a93a501761acc35e8bf709e238e205dd6d518e902d605a80bb25d6045c1b68093001204742b981ae8177024c00480d31a3206bc08e817d04020024049836d06e20e043a2817e816b00246848093823a06bc05d80b101a60dd41b683710d7e0a2c1e68cf5025206c405a8093056e31aa168ce1b074d0ade35f837106da0dd406980b1017606bc08e83cd025206c405a828b19ea024c100817d0891024e100834d024e142415b82010d661a4c34082d10eee1de43b8872d0fba1af43cb81b91d2214bc1d4808b01c205dc1ee803f092647bc35480930de21c4c8fb82f3071e059c0b58d80871f3aec0b48d6485e705044eb8d650bb212b2168c127274a2fd215bc20102b204840a0833f1da502d60d8811d02520dd435f836d01760f340d790990c522a4c5278a1d1552298c1bd850906261acc340868f1d96092c3be87810dd21dfc3b88787103e202442787992a7e0c9cb549479209a17bc2f696cd074a047c99982f30eaa1d6c36c8793016a018432b860c8363034c1ba8a9b0d7e0db41ba80bb079a034c67b8129023a0804069836d035e31ccb6a87710f2e0b441d341798aae3b72094c0d301620dd435f836d01760f3467a811d035e0a2c68786bf079a31e4551817d025233f461288a50f122c243bf8eca825305f42848127069a5b540f9876f0eee43548ae872d0fba4a9c2bc96ab239614bc25d8487007e2dfc2da87f30dd904760588371195a04740698371194d0476004811d06e232da08ec6bf06e20db41ba80bb023a0f3464f411d86e20dd40d7836d023a314c53a817d069a5b542e8960d0edd04761b8836d06ea034c05d81af023a05e40be8a74823b0e3c3be85090d661a040bc8315036221bc0938129023e04745398a431122574c34787ed1422205412585ef0bda488a08ec5250b5204720bcca5502f20adc2ead3991be10e3e29287d90fd637c48ad811d02f106be1b88bab06da02c406981af17362f641c78bd0879b4264349851324d222ec1e691c7088a59da1e6c6930799075e441936f1d9502ee00480bb03ae2f821a8c7870fd60d4433888168b4f435c96b41d786e2002405d81d7196d15ce5fb9551190d15b6688817d0a9330e4293d3a521c2220a278c5091be2574c953852f0aae169c24280450f7d075e27880b10012034c05d81d70516425c8bb876f0eee4574396852702fa3462293d6ab294a349a278c0090176075c0938d4d1a1111b69758d0088930e0461443cd8a2647bc8ba854e871f05f41008b8907030dec3c2888285fb0dec87942d186f630c2167c16d00e603c4079900083af0dd40048aad01771afcaf0400985fa075c167800901760b442b183811b290e369d89050870318c41b88aec862f1a2488c42fd859e002418a80bb01a645dc3b790d522ba0bf418b91190cce58bc2cb834f82fa4abc18c857c862f0dd406980bb059e00240eb82fd062e02c43188b18862f45dc3bc88310eee1cb455d8e6529490bf616780bb00120a2c18b80b106ea293416780bb001245dc3bc883103ae0a2c18b905106ea28320ebc2cf001202ec069837505160b440eb831705fa0d3cbaf8a44869f45dc3bb872d2ec65d7c60742fd81760b3c16881d701a602c41ba8cf52a5e0bf40044317a2ee1de441882b3209d0bf68bb87770e5a2a4cbb18cf683af02c4069837106ea329416882cf001202ec0eb975f1919075ea978c9b22ee1ddc3ee872d0ede457486a831503ae29b45ff817d21fe1a2495793ad063217442bd42d181620dc465682cf017600248bb876f22ba02c4069837515460b440be8d0e85a3229461b41ff8cfa35d2004c36d0162002463c41d987ee17ca004c36d03b2034c05d82cf06ea02c4abb81ff0012) (ReplayFast.packedGroup 6 0x1a04ac9474185921d02391c5590e451cf639e8642972712c4b474b9180ba59f25c7c1db2ddd187e31a861e912f146c44b43af810e0eba20ac6890829210e0ea8842971b0394bd2425583aa0952059c1d501652e2e2599240841f07541074b879f4a43425a9c6b5273d0bce1798b52969b1a4c8c348879f4a221a179cb4d05e6158c5af4b838cf646c429996d296fb01ec70646f98d2e1be25bdcc370b3230a25a7c55d0ad227e2545c03308462a2a4e1cc670b2231a2495d37b0c520fecb5f89c3125600da5a5c6bf057527ee2c989fa93bb27745904b49831e5aba59dcb010c5a33b24efc9df15792b2661b85591851295e52b8ac8966328743168aa895d72bac56b4b1396262a4c2ce8cfe962716642d08aa295ff58645ec4aeb8c5a30f2574c41f2d6e47845434adf82ea040c0b94ad586262fd2564ccdb0b462a4a560c1e523550ff61fe80550a752aee0c98abb0b1619e4aa44abb83261632555caa70c5a2b42553cb3116751bfe20f86ff0cf22a860aa95490aa52a7e03680f6953b2854a1b956495332ee45e2859f17752a5e64c837b18c92a465488c1d0b3e3092548c59b0b323062547c36f10d2587a546c03315171474b1d46ff8d2a107c37f4a15951616742d18c1c8a93152457f859d1429241e1b589069517291c2cd8a4c93e727cc60c85a3149127ce2d0859f148d279e4f985a113cd2a1e34a93c2937326e415d4a858b42049caa64a83ad7e21da53fccc10b462a0253dca791b322a2253cc5a30b2e3382539c6950a2646ec93483f30eb129a67328c84940715a42b18a0294cf596c6fd4a6391364baa530c5a30b2e306a52fca430ccd295e2d0859f151129563b7877b218529466118595183129165e694371859290e335852a94832b443634a398d120c4c0928561275928d61f9887694630fc42f94a2f961a18b46824a2d80a201540e54a2bab6e2b2a511c4010be5281e8bf960b19fd25e628c897893f7167c67049f395fa168c50b49e78b3e28524f0caf70aba2c324efc62d16e527763168d2a93b327642ffc5ff163127663168d1f0ab234124ebcb190b322c324e9c0c501b214024e3c9c715ee18b466849c78c6218ac58e49c5ac922b021d5c3ab24351be62b186f89387101c4dfc6290be526f609389ba82e357740b849bb9446192c53d49b9aa6e0afa4d5c6e12d9617ea4d3d6830be90fae1f588769347146c727499f82de05cc0249508933305bc0b9813500e5265685a8e56930f145433d4981809214e24bfc0090581100e20185370a6a0fbc44d44038a2e146444d84030a7525e644d853692eb164c2cc8c7092b31a142c885a92189254e2d0955492934b0c58a42a58c960a92191c597064524de8b9932b231d24ae0998668923b08c4aa949078722221a482c15b23a523feaba92ea86a30e1cb6685a902fa0d4442448ef8b261424b0491768dd70c4c19385a50dd61dba2a6c5530a9a108c98648e786ea238e05181c691c316a4a1948d99cf20e042d2817724712346b81963c917b16e44be4465910a11944be48bb8d3645f43448c1690ab196c32e80da85cb0b945fd82e510aa311a172c2e506f6599460b47e98fd215f245ac8b50b46167465f48b594fe166c53d48ab818a49ea0c4c18911052296666856713d90bf618a82fc8fff0dd43ff47c1a3ca0aea00cc0190f811d5e00c87568cd30064334435b80320d6a30cc0190c31183600c860c8cb3006432c475980321d6244ec01921f1226e00c920482ff00640bf4899803244fa0fac01903e9225e00c8e5088cb006423243af80320eba3dac0190f69224e00c913484a70064129488f8032512200ac0190029223600c8dce91170064a68488980325bb2443c0192b81220e00c96d8910300648cf487d80325ac243cc0192cfd0e4600c839090ef006466b44ef803213ba436c019249121a600c95b490cf006481d48638032545a430c0192791217e00c91bc90bb006499d485b80324c2a41dc0192195207e00c92449037006492340db8032036a01bc019006d146600c8518902f5c4c2f44815874a09bc17793ca8ccf4ddc333957a90130dcc98d4805a90227b23ffc0a305811ede1b687b68ffb521432147d780320dbc0c8939708f240ea055c0ab278a01442fc476789ae42e231cc6b119a90efe00c860d2cce00da1c1c31f0279019613783be80b70d740cd401980b62524032801905bb1b3c98c4019803257ca124cdd91b8e097c6f6401980320b72031c5990b522182012c31b04920e0c19a4019920e18e41a293e1022e00644c08025104e1dc49d288e6804b1a2434d862900c5006631c834500ca1b449f08019004a419c0a246398c721ff443c433b8966103a18bc57108f503461bd96a72099019603295f280d31accb6b406380d2018c9e040cf86260c5a033c37501460b0a032c065284e1b3498c4065868203443fe80650c725d7c43640658ffa019408b876710f1019606787fd13020cec2d280650a4a018c0b9806900ce009400c814310fa3c1c77787d710ee182430294ba8ffb01940318416891b19e4246463980ca018c0b940d180ca018c0b9841710d1033eaf980d10d5a18e449b80cf073a019c483898712f222d41bf93228faf01a4033946329ee18a485d47c18cf218343dfc28706cd1eee02b939a8f6f0a041b281ed23564ae23c2c67b06be5c8a3c0c6870d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d9c02680c727fe1914369821b0df2190450c83770d8128662fc83f30bea4dec4348ab30a322fca322c5f5016a17e431b8c170d2e0d0418488a3186a290c6f29767018e4ffc320860f0c9e191c0629079009a4f149bd8a190bca16941e994bb0eca1e142a88a73250e1912521cd03164229ec82f4a198d2e02d42fa8c170bf20c241a0863707ba228c34f882710521f6450c8de52d96290c45186970d3e209c3c38771068217e49bd83f3080e25e40d58ab3863a323a50cc67d1a06285c53d94aa942f2c140348b1693cf36c47638ac6938b28646d88a16937b08dc9b842038d2e279c34d88270ee21f64101905f14261574587464585fe1912149c9e720be2712101c6bb04060a4c2ae89bd2a41297634b85491426417c2b18b1a8f03279c52f8bee85272b143258ab284072adc3258afc816b17e41ee88a30526080c1fb80b514ba32aa101c2930f02080a521c67d1486348466d806919ed290e6d88a4294bb324cadf8c6514ba36b2649cc930aba18e2632d5bf0d36209c3b88c650aba2a045da891b1825319634d88270ee2342c5b18c291792319464f4a599982158c6734a4794b2291a3c0c5f90bea228c34b84530682305c6b089e71a061e046978dac99fb2db42b18b509513192c6738a89229e2ef2655d635104e1f646558db114ba2a6cb758bd0995758d441387712b7e342c52e8b6318522f2464f905f18cb0dfca9f82990dc902d623888571c8e326426580b497832ca47638a26948733846648ba116d5080e34b8202940b290c40842938bea17e434b8cfc83570e5c2fc93c5114635147e18ea3201a2cbc08c8a0505260a740468bc12302308463293a503564aba644d2af06aa0c6c5c44c7784fe030261ac61121061902577cc8905c92b9e418879f104e1e1c56c8ae72a622bba5d7c8310f3e209c3c38c3518ee54c46554b4f975e2d3c2b08cc4991f17d460b8e3a989b36c4647838706fe14ac626850725e9358e2ae8db0940b2cbc08c8beb0c9628124e2cad9138a37126b0c5f50bf2114c1848de49abb077c8a14d1d9a3a2d026abc27f0e7934fe5b6859916c534f68ee81749a7713bc2f54d339bae097c6f54d2787e217e2690ccdb0c962d8a68ec64b18c5344659c864b183d024e04985f89a1b096460b87549a072af43258b009a0317d42fc8cfd87f618f266eca6b16e92d9620285f8952b2d9466e808d152906a60d48d87001529b613f8c908e971d2c2f54a6b8c9633ba52dc0370f6a040c2a74a499492296c6cb8a6c94b329648268a6a99f706bc7704cf98c86021cb36803699eb135c7234a5d94ba16842c98a9a99d315645b14a7794ee4132627cc790b3231aa625cc4f0b32312a63ad5e51a1e164c67f4aa5ade216ac6c449b7a43e26da53bc26f0601279663a89e5040a2a924f2c9e518ea29da66bc84f26a132fe9f784711c8d32f62df8c3299770fc401b4cb18c9e215a0f4d681262a07a41b1439d86c20e74624c36103ca0d9a5fed30d24061902502d5af17d5268650289a0841b08349a6864697d72fac1c3837f18912fae5f5837d17f932be8148f9f02be3d22654c5b9077d32960c8852108f21632651c0d92a21328628e94a8936f31f44db8cb099330314063865e992b1a34363911b1095324e35886b319f52a8620c8aa099235d0415d4c8f823216845f64c8b8b72355a644d6730aba2fb6bb7964b06fa0dfc5f64c87a0c2191a63dc4190a9531d60fd81f9195d31c635a8c84940b281410089e498db4c343204c699a1615646924c67882e46240e34c6188ee4a4a62fd5bf0d393176901883c98b716fc2f24c5788de191a628d37b1875306eb3b842713e3306c2a7476988461da24e5c9cb049627c2173c2e71bb5311e0f38552988b0f3c8534c1d8aea38a2578cc1d15e210ec21e8e10933b092c4ce4c3ba152584401b4c39a61a500c3204c33a7fe391a615d4351aed3096bbc977b1e2d308e6b3825f1ad130765788e17086e38ba60dc0d723f1306658c84df16012bee0b7940495f302642814af19c2638ac21c8e3494272bc457c8a132b5e2bea127d409049e0b248024c17ae06303e3098642981714d4b6485189813513c6fe4c059bae10b46ea4c01a04a40542478ea497ff17e443c864685cf376421b8dd485130b9c1444bfb801a190a5fccddb285e37225f8c0df22252fbea558b0e86a333341a88a8097d303d493e4a6794ce3802537cdf714de37ea5f3c40109f52f96079807697bb137c677435198b233546098351199129be2158df48df353ac37c8cc494bb33dc2cb8a9293f727ecb164a5994b2168c2ca8a5c94b3317c2cb8a5894d729bc64a859714d52986b55926d22ed14162b18c550a0a4142525c55d2df1291e5308a470b2a292a528d63314a12f6e043808327192f562ac969297a74ba4200973f048219a25e7c08701060b025e5d3ed1ba12f162ae8bb494df168c2ca8a6e97874fb494482c297774f6c90a94a4977321842fc4baf969e27b25d6c26f1ead28a6acf8a28974f07e45474ba5ab3e2d8a574c63715d12e8e3b888ff159527e60bb8648836306c42c789f89743192c2cf83e114bd2a8e0738904951f29d41028aa2933715a44cd44e9ad822a3a074c0e909d11d463438750816712d40594b8b81ce2e2a107c0e7041d2e7e31b95d6950f18dc543405b83ca016a36fc07d0dbd2e7628b961c972f) (ReplayFast.packedGroup 6 0x36c40d6843f26ba125a101c025067254e445186890d36209c3ec87710bf20f7410186f906a2278452f8ba484071a5c5d88202867302d48ca833911461a2434d88270ee200941a8959f070b2d8c48d8a2686a32c3448d8a1c86731a2405a9195004a228c34d882714d21f645da8bbd16522e845e4419d868a5b2c6f24025aebe263c0128a5d11461a2434d88270ee200940ce80b506e217e42038c910a92263c9d289bb022e158c97d828106a100961c68c1f071a228c34f8827033a02d42fc898f0a92111445a80250cfa0f349b4878118c5009666088a30d3e209c34488250ef620b43dc878706e217e42038c9107ba110426e84e112aa0c4c19c826f051619341408c63004a48bc1c28802916b0e344c78ce6871b228c34f88270f0e067405a83710bf2101c6488549088a263c50c8c3704de293c60982810a0a2fd418a88b5071926ee3c389ba9433228c34f88270f0e067405a83710bf2101c648826f07ba263c4dd8a19050231647ab8cd494331a7c41687b9137b137c22049bb84de0a0463c8f571a4915265c4819d11461a2434d88270f0e02d41b885f9297a1e046488b9b04de3d5c5f14445888a2bdc2b18ad7033a2b2c222898f016a152418288a30d121a6c4178801104e1dc49d28b0109f6287457b8c1918aa17e40d6929f1d69152645186890d362b2c0ce8445016a0dc415d826f104e1dc49d28549160122d60d183548a9320bc40088270f0e287457b8c551a96068c6448ae2888b263c58c419d931e067445184450ac6304c2b188b50c7219f43448dc50d3626ec4138b511c922962222c98f0a9206744518a49186e1a2434d88270ee2567c5398ac4833b111459c88a30d121a644138771137a4e9408b819d0d2e1ec42fc85f52d164bec203863d27fe191c320860f1432144cb914445914626f42a48a15131e34442224a158d12549cacf49bd931e080a222c69f21f628520cec549131e228c0ce8ab7088a2b144de8a5c958b2b142b18639116a37145994ac5944a2cdc5ab85a30d124eac6e281170d664bec5b4444589f61a7c4138771142a0f345b68b5116b2460426f8d46833b263c0ce85490d2e17d431e85f9080e305c4518bf90d3e086c03a807302d6209c06392fb0f0e4ffc3208647143209bc2224ab79492080a50ac2372b3e28548c84a739a22567c5b642038cfa228c34f882714e655943e282030bf20f745ec8a3b16522ef426f849a94e71adc5ec8a3b165239245de4549931e152445184fb1a062c6457b8ad70ac630646a38dc4931f263c1fd85f8931f02d436890ab131d26a634a8956931f263c05a8be92c51263e05a86d10d2e4dec2fc85f507e6101c4c7962912f24bac299863d05065c4c4d4925714e52a2688c93ab062a2fd24c7c5f5182e17e44518697068a5b2c6f2898f15ae2b2c50e8415135929ceb528a13986a395a4d4c85b07720dac1cf498f8d2e37946818a130ad226bc4d495af131d280e5e48df117a1229650188a494d32f145e44a5d986e158c6094a4997b2158c5da49e19a422a245e044459a2234747ab8a691911067652c864b19f902d634b85f90bea02d40ce840107ee0d040048bc313c2093c2228397148f2bbc6f949e180124b9c8d644458d2e02d40ce83410bf217d41fb80091786228c12783970d3e37cc2fc80b5049e209482a88270fb2067420083dd17da04646d88ec7175e31345c2424f86da0a0439e419d816a17d42fc937b0d2e1e041cb819d0012093c1a089e1043a111422983ff1be632445f6827f0ab2158443089b704c2054c2a985b9197927861a08781072e57448608aef064218f461d804d1be5093e05a80090bf21e042fa937b0d2e52f41f98c9104fe00dc1f983fb049e27824e2c27f09e2191c32d847a833b17e405a87810bea1a5c322819d0a3627144f3d5d121820c84add49c5816a002434b86450bf217d49bd94bd07e6324413f89c5006d067634b83410bf202d43c0864513ce43040ce80091aae0c840b1873d04de0f742fa937b114618f434f8c3b0d2a209c029867b0f0e1f642838a470a560bfc52449e78bf202d40048d570d2e19142fa937b297a0fcc01b89e18a2618f461a9761021a395a4e2d2eb294e57723c0d74300a61b52322c5f50bf2114c1a08dfc840718e445a91808357079c06d40b58bf217d405a864503560fc4202847110ae183c10182938a361d92101d37b10d22acc30c41ab816a17d460b864506121a5c1a086370bf20f749bd88a30356574486087810406379402684090c1a21e467c83cf0c9e53e494185a52976331a101cd030406198c14947818bf217d40d58c1706121a5c1a083dd1146086c34f88270fb2340c3c041ab816a17d460b864506121a5c1a086370bf24dec1f981ab1bca5b2c97d889b15660ddc127c6c119161b4a0d5c6450bf20fcc05a85f50c6e4dec4518d03035629745398c8a8357228c34b80b50bea305c34f88270f0e1dc42fc8407278a0c241a085fd1f863f640d58ff51d46085c50c8741049d191605a85f50612305c34b83410c6e17e41ee937b1146191497483f1080a27146f297672c6e279c52189e115dd290e7df8fcf04be3fc24f3c5f5016a305c34b83410612228c2fc83dd0c6e1914974821b1389278634a8ab3111527164f0869f104e1f644e289e71619191605a85f50612305c34b83410c6e17e44518a431bca)) (q (ReplayFast.packedGroup 6 0x9434b83b3228a1a5c0128019033a0e342fc83dd114630a461b8bf51a221ad439143b3804a00640ce937b11460bcc5488ac91a2252ac621438d8bf24dec2fa836f00524fec0c88ca5038a1eec43496d309d22acc61d886108a61b4c1d983ab2cf221f40818c671bca26920cec8a3004a00646e0819d00320f34528802511461a5c014838d1a06417c56c43cd9146009400c8dc126f617e4128819d980e30a45c48c1f2c722fd4544859f0d361ad408b8dad104e34443c3864902ee5aac6214019804a006445186890d3600a40ce83cc87a72c642cd8b008033228c34b83d300320094369819d27f6110221fc8270fb2080a00cc43f11461a24012869b104a41540ce801908831a2434d83cd904e1e1c1e6401986e617e49bd8191194a1eec43484e900322acc1bc83ab25b219ec43e85a50a8e439463389ae87a711040128375033a1a2445186970052465434d83d308891526a5e8a34888b209482a83970bf217d41a08ae715b62904327864127fe031c8448df288830f4c21fc19d0d12228c34d88270ee22b2c9d2811725d61a2434d88290cfa340c50b89fb20bd0f4e451819d0d12009434d88270f0e4dec2fc8251079b2c841a88ae2876f17e420383f326f62acc43b438586722f440348bbc86a34e840328f5684a337041b78191194a1eec43380190e7205fa119d0e913d9067634b80250466025c2fc83fb033a1a2445182510d36209c3b8959f070a33f41a843858bea1a5c2fc83fb0c7a101c1f9937b06ea271401b940d2ec10d465b68b5916d656a44ac8b7684a31a5c0128233012e17e41fd851504a2439c45242518d2e009411980970bf20fec1ee937b033a1a244518699142a20b43dc825120d20bcc369425196a22db44de8b58812f370404b423384a208cc01283750d2e17d49bd85f91aae0d441c283b70682281c37c886108a6054cb3043b786ea17e46ab937b0bea47548448a070df221840a9812f02d90e164518251004a08cc1ba85f90e7a00a43448699104e1f643c3826f07ba0e147ab8d1b1b62342a1c2cc731b6231aa1a8c3750bf21cf413d80290bea305c8ca8341070a0f3410e8453186646d46f242f393460bca128c0250466228c34483750d821a6c12888270ee2067434b86d306a255d43244351aa06062c179d1d506ea318444b888304f60aea128c02506ea1b04a818697232a0d041c28c770bea17e401483cd16922182119c6970bea17e460b82f304660d041848d611bca4304ae8804d2ece5a1c5ff423385e61a5c012838d0bf2067445183730d121a6c41387710f0e1f64acf835104a233a4119435187ba2d545ab8b3f16b6533408b9601104108ce344869b104e1dc4acf882f10021e1c128859b16ee2d045528d1727423d5c11995a327d509465398b5f0b3e0942179c697004a0e342fc83dd0bea305c9bd819d11462acc17983d3076e0d42179c2f32b3e1de4418917d18d10bce34b82f313620ffc1f6887c87a71a2434c8a15104e1f645b18db116d50ede1b78ca5032207143dd88672da60eac1d684531bc90e362fa8c170bf24dec6e083410719094682f8b708407572c5e4419d804a1a5c1018251012f17d42fc83fb080e0fcc60b937b21d20674184968b061a0dd463b8097279e00da128c69704060d042fa8c170d120094451825117921a6c41387d9076e15645d88ba9043a35845eb80290ea22e621dbc25115321a5c2fc83dd0bea009429585070cd60edc322802913cd0ede1288a9911460ce48c042518d2e0d042fa8c170bf200941c283b706ea00a406083cd043a113c2298de52dfe094432085e52e42071a1e6c3971786291a1dbc697004a0d042fa8c170bf24dec1c6cd61061218f486095d1033a3794026907927da17ac1e98ca92d3a05945094385868217d460b85f906a20dd43228029178618f486095d106423794060968b04a20c340e58b8327ea183c3204351868217d460b83090435080e2fc937b0bea009434b820317920fec1f984070c7a21dc975851321d21a549b18d7f1c79080e0128dc12e6217e40128dc10a4a228c3448699104e1f641a883dd1532080a1a8c0251b8217e41ee868911462f6434d8559104e1f646d8833923aa0ce45f1802926f62f445cd88972742193c9ea43399652192c5de41ff824e4e74a4d869882c733241ee80ab8a1202d2012c0ab114617e401289f3171230a42fa81630c6e30f43438a4f024e0f740ff8a890f0234420ffc1ff230a560205ac1272c12246a055c6890bf217d40b1863708a60ffc60b8025016a228c34d88270ee21e1c055833906260d44ad3838506e21e046488a8919d609bc7ab8d0b12362aba19ccbdf17b22b2c5e4824b0ab2376a055c8a30d121a6c4138771004a02d4055831306a2569c8ca83848157009452b88a30d1217d40b18637182e02d45ef8acb049646545de8a3b01562ca4325808d1a6a36b2101ca5f29562f320b1c163004a080c6098a4f149630a2101cb8902c71a2434b85f50c7a17e401290c102c657441ee80b511461a6c413882f0f0e1f6440083392a72080c1b8878117860c841c683b7151233ac1e68cdb198a2a4c68590f519fd0ede1b895d113d2314402982c3076e05d21e6d5f10a550e3601283392a72228c344869b105a1ee441387d90f8a1a5c2fa863d0bfa17e41ee8bb117b22ed45658a3b177a2f2428284df0a62) (q (ReplayFast.packedGroup 6 0x27b6a7a9176938b5cfc564959082c7331409386bb0f02334c9d58d730c521be42f992e702c502ae0558cc8813752fc1b6828125720cb462b888710d25cd404d89c48f03304c4f68781100b18d48484781900a32345da8cd10f022b1c2d28cd50d9a33342d48cc90d26146c2a5930d0b0d2b1e4f691ee8f0333541bf83130f01201656388048f032ebc40c424f80520a042fc824f06021e02563cbb5174a33344f68cd518262ec45e2837f158d2f1618993730a26323429b811721e52ec66098cd5174a33344f68cc5024a2ea456348198d1a0cd4afe881897530c4c1bf90f2974b27b4a414ac7a6e632324f6cba919a2304c57b8bb116a233545638231048208fc4f6876f0ef62e8462c8ba50c9e4ae25d2cc1319aa1a343b7905517622d44349894d0d8a16941968b4d111527b65e289ed1752304c5da9505024a2f046624ac7978a0cfc3678ba919a2304c57b89ed17622d445da8cd50bf22e943b7877b174231640148ac70f012e969d38ba5150200a462c4bc597622d440048ba919a22ed4609831319aa0cf457b8c8d0d421df4374877f0ee21e1c4278799064a53ec118864f2a624ae462c4bb198262ed466a8bb113da0cf457b8c8d05ea2f0e11b955c97632ea46098bb5062605645d88779178633145e28bd7199a370419f4bd78d0218e42cc886f0d7a33243258cbf19812f165da8c1317621dd43a7869317523354540957f191a1b3c57b823719a2304c57b824b0d5218a41344bc382b22ea45e0c5130d2649a429b83f3183638f25d8d501274a35346624baf84962bda5d4c6910c6a304c3548691176a335436786cd2e0a323466682312bfe35c42d285a90292440c66442678496567c17a8266974f18d4b7a4ba5ac0645dc5a8812120d22a025d0c38721d90c3e18782a0973b2dac17a8b148bc75c7483985e2973335446aa825f1aa529863cf87790f1a29825c9c241047e00da5c2c2271c952dc602c93672a6e08fc50c4b5f9bd6388c1318dd68e83382c6f382631ba5085e10b874104be5caa5adc5510aa6146c8564b5988a65b2a547ca8f03f62e9c6564b578d7e0c248d3885f05812aee18d868d2842463c2d287992726153a311d7030c4526966ff85751b350d5629e90a085f7117c17d8354911308fc444889b17a5199633789a50cc929261b7847128fe2aec8408a4896ab191c391934c942b0fdca738a151c8d2d263409452967f21a498a4b378a7e151c84d45438a8614f484d4b3380a24c2484043bb904e20943f590550775297e52f82ea9637050476946dbab8a1b6c8b181611b011b6e36d8d64962f2d8c17a8c9e8f4b2c5c79f8f411cb61e9479e4b1782be3e5473b8f910f4a3e4a588c27b05812b465689662961338142188e06933b03648da4993933a264a583c2631bdd0af6b81946505792c169fb847a95fb132c32f4af9a5d200624c0c0710bc22602577cacf159214d2573c65b0c852b6e26785c6866328c41988ad8835306a4286842d1b052b66b5b8037048217d256ac4070bf12b3e11f85f8959352f428c4a57a136295a563c9e1049d25e64bc8519158b0fcc29a4ac388e2594a44cc4cd11312ade33f868117912ad686781b8954b348c2cc8d08953f2a7c584859316212a7e2c88b06953358145ec4a91995a166464f4a8985ea2ca20d7c00b035e0a5c77c47bb8b6e2e7229cc13b0f7614e2539cd230b3633ba534c46f2aad27ee1b989fa94bf4f5c50b8af9218d297602882e294b3348c5ee8cd294af4d8c6484a51a5ba11c45234a35ab8628d2525d3ed23ba03cc25643f981420fe4276488998ae0fbc23782af09550fae1f58888922f1dc43c38916949312a4320864701320d6a523ccf50c812906237803680cf028c1ba87ff00ce4c9c0e3827b04fe4984082830d09524fd42564a359936164464e476786de1d9a50cd1cf077d13d627a9100942f11ac50aca150c8104be0c6812f0389285623584cb0949284e1c38916940b363c3218287006d27ee09a96068ecf11c442b947f03222aec3b34917a2ee421c48b49e993d222023ebc1910fae04ec3dd92f893e732c4a7d49e9850e221a4f3c7a123e90eee92d83bb27992786238832c81370a04958856d01360e424e2c281257219741ce49bd862a2b524ddc31d1c751936010864c936300241bb49af8ae2420a4d2c26f2ca1263e07984fe916b10046054897a6f62262433c68123fd1fa62cb87e88ffb039c8b747b9878e2e4a39ec6bb26c91ce61ac87fc877f4edc1df472381b216d2331c55d03fd19661898315159d091e12393ea8313352c36a91d5010606242b683908c9b0cb42b6847a8c8b1a24616418985020cb4ba992b909a206222dfcb89070e2e6a2ddc563156915ce27c8a9e8883167c2ae83e1088113a62dd8477258912063258ce0888b144c32c44418cfa110441386990cc6573a220c7d91409108e2df85e50996043a1e6cd331b850ede34d917d2b790ece2fc84530be90e360a28174833b57742b94097987600dc33c84230aa900963258b76803300940ce88a3003217e404b83b7071a41a41fd937b0d2e1b4c60f8c371886304c52e84df12b20bcc618438d87f6344460f8c3714ba2fd42cd8cd8812f00940ce83b700321a5c04b8d4d11462b6456794ef1585067645180190bf20f740ce838d152230a45648c1f186e30c462195eb12b2120482f438d833a) (ReplayFast.packedGroup 6 0x58ec7e981651dde06b401d929d1faa0f442b9c86922210e7e7c18fcf1ba203c41dc8fd91ba203c47e583a30596074c1cf8e89015a275c7eb80c30bae15cc0ac816102be3bbc8fc8f3a8ae701ec5f88933124e15cc432405980b237422a3c4b11fa901667ec8059015a275c7eb80dd018603ac7448f830bae15fc7e8848f0a8e06840d681a51dde3d8c4b987530def3f542b884b113ce47a22a3c0eb1d12275c7eb857f1fa2123c2a38fd31fb23e0c2eb8059015a037491686f30dee1cdc3ea84e3017240f40af85998a8a3cea2bfc5471fa602b422380aa8a8f03ac7448f831fb201644eb8fd70b323f444a2847d09063f541e8857f2e3a09c42b88f63034a073c392818301fe19ec2a38f3a8e4b1c943ea91fa928b275c7eb84b31f063f6402c80ad17161f3c3e691470f7a1bbc90b829381d63a247c186e31dde03740618091052606840d2857110171d4c7b145999f0603ac74489d71fae123cbd68b8a8527037406186e30122470c53b41df8f5a185a02cc9d71fae3f6c02c85cf1fb101667ed80591fa60e7c7448f8300f601844eb8fd7015a1ff414989d71fae12d40568dd101e23f2c1638fc903be1f3c8a3863f12463f52149cfdf1f06018405689d71fae0a4c82e87cf0f9616643f9865301651666056914710150a4e7c1807b13ae3f5c05687fc80b33f6c4a280591faa37440788fcb059a0b1c2cc8fde80b3275c7eb84b5146a1f343de86ef00b2016e7e580f11ba101664eb8fd705960b1c7e78fc9073e3a24241945d1f6e089402d8fd100b2374453482931f05016e8f4922d0ae215d40d0805b1ec529a606380bf079e111c01b90a72bb928d605689d71fae037427184831d1203b4bcc8fca928b01b4439ce89073f03ac6e841df815a275cbcc8fd680db275c7eb8fdb096a02b406e807b00da3cec02e81df073d01b67c18fdb03aa01ec4eb8fd7096a02b406e806d073f200c05e87cb0ae2138c23e8483146901b605689d71ba20e7c0368fd90bca21cc0b091371ddd0e7e2f28944815b275c7eb80c708523f6421b8431087a37447e88fd31fba03c407583cf015a3f2c7448f831fbe175c1668a7f1fb60e7c0ea90a114d2150402e8f3a94ff275c7eb8fd91ba203c47e584311fa610f47ee84371fa202b47ef82cd096e3e0c2eb80eb1d1201ec06e80c30a8a3cec02e815f03a2139c4f1920f090629de77789731fa90e7e4eb8fd71fb210dc7e88dd1009a10c47e983cf017e21a47c185d701e217941cf83b9136e3f3a534c9d71fae12d403d80dd09ce02f423e84830ae228d68418fd493c706b4891946c873f030c06280bf10d20e7a4ebc0f31ba1270e9a98f6292e706840d28f63020a25ca4a6c28f0b3318fc7e442938dc63bba032cb1328f601943b38c7480cb51ec5bd859916f60a4c4e18a351a2625341bd868d153e0bd473e8065283d166614989c30b322a446df89d714ee43dc1ab459996f651ec14989c31896278c2cc8357283a27ca2cccc7d0b3231ba149d47b18ea29a458989c305161d9c2388695052529a64eb8b1318ea1d9c6278dbf14d2270c53f8d1f0c5a45f441387712c062a6253fcdbf14d2166468295a316f529a6589837326362a924f1cae10b322b724e1cb1328f60cc469f481583220a0440a49b986f619b24bacacf2d6e18ecae84619847e090430c494d92ea270a175c2eb060209fc97a84050c19238e54789e28fff52e45f0433181460dd49bd8331297e4dec1ba932711c604144a687ff0bf209fc65d494da6f617c45348b928663288c2fa83312d690c66b6a876f21aa45749538319255d219e284812710cd252eb4589b8902b1edca3e466da64e045c8bb876f0ee245743cb8815245d0cd633f866c848f0cd47ab85ab048d251e5d686429177044419047818b3a04849d381fb1569122e98e96cc89131ac4ab0438182ee0e021a4cc5d15e10bde5848e0885430d2478442718b062dba11ac6f30912122c25d808101be4a648ec8209046a09c417b82a0835f06bc67d4769803e373237cc1a51d4900960128cf08acf291c2c34561945a090a119cd27003100be01787691875058e0f6885c81571e04669816301562a041198dc1191a304c2b386f919aa0dfc66285610b9218a42fa82311296251c57b8bb506262544aff955d0ee6130c16681d505f2483a37cc1630c731e0431496bf0c7217d22b3c1630c521e0466985f50462304ca1b8bb48467058c66686290f02334c2fa823118262ed411986f9286d08ce3c08bb50c52334c2fa8231182602ac5408233286d058e0b18cd48467159c1194163976a1e04669917d104e1dc40b182312a7e304a0b1cbb501562a043c08cd322fa209c3b8801902c63164a778117264e2d44b018af682c71e046698163191a45f441387d901562a043c08cd30032243466692e90bf2331437c83dd299a36c408b941b1991058e3c08cd322fa209c418879f104a1dec3b88af7176a4bfc60940ab976a1e046698163003208c40559371182502ae3c08cd302c6006405586290f025afc31cc5f3129a4bac3ab86952bb502ae3c08cd30342058c53f8cc5229e333431c8629182617cc98283dd250602aa31cc78119a6058c00c8231024e0cac3bc88311175058e3c08cd32b1a33142d0812702c633548be88270ee21f64a9093910655058e3c08cd32b1a331431c88a3182658e4118816308d9)))) (q (q (ReplayFast.packedGroup 6 0x46a027c4b709623f7c0278fd48123016c0598fd1008a3f5c01e8e891f0606ec7b181cf001e17240d080e70416374439d87d50e6211f47ec85e5094a10dc27184b71fbe013e849863f1f9e09dc7e440459ba200f474481bb1ec6070402781a1001e000402284c7089601c40b28f3b09fe03fc2e4849f1faa42047ed857509762e3a022c03d1d120704027800f00023f4c02284f300e242040b28552808b02cc7e883c51fb2018401e8e891f0606ec7b181cf00fa070402781a1001e00040548091056a4d548408fb71f923f6c0228219127a1ebc36b806f051d02462e4805b1f9603941058735228e24f404840b3816602e683c8dd0816737447eb80b31fa612cc7c1800f0b92016c0d080e700023f64218813e81670004bc88dd0807f11f4250854709c500f66e88f8301663f5c007803f1fa200f40008fd9011606842e4805b0bca17ac35f81c701723f4c21884b3027f034c08dc06f1e75034e0e88a37029a1cc205cc057088e151409f813700e102ce007803f1fa200f400081a10b92016c22880d320ea3cec09b8f83146e1cd4389813f023500fe01e8fd9007e02cc79d4091a1023f6a01fc00f08ca00fc0d081e10f661bcc05c922d01223f4c7eb847d098e00040a384fe83c3068400785c900b61cdc51b8f8281730f14216803f0b92016c496840f12463f5c05c84c11faa3f7c7c1928b05160c1c4a68fca807b037c7c1400f9ba207840078455007a17ca0f2c4c12815058608196f6807b003c0f084511ba1003e7eb8fd902c200f47e88fd91fae0784214805b00023e0c0738dd1088e01bc7e98f3b0966003c0e882c5029a1cc43e5942b2f320e84a1c8fca829b1eb4387840f002605320a7c4471ba102ce000814e807b3f647eb81e10852000401e8fdb1f0602cc79d814f80de3742059c1d501ce12d42e7805b058e02cc2d88571029e3d8c07f91f713ee1c640d087d504aa138a0a7c05b020a0a4c12a819909c607943e78b911f9e1c4c1c4814e852706840dd82931d110b1e073805b0fee1fec3e8873b09c60b1c51b403d9f060f740f08001007a3cec0379732807b3f5c7ec85d701ce0784214838304aa00f47b1810503ce522437b8198807b3f5c0f08dd11fb2175c214803d00b647dc09487191fa61f9c226841f0ade27647ee438383a23f5c7ec805b034240f439986ef245a3a240dd81f11ec50b1e0d08254825304a430b4255800211f424787471d11083e1898a55274907861078dd083bf0004bb38dd0827f015c082813f1332050a09fc057027e5d9c0b9403d80b600f47eb8fd92ebe077c0f08255058e05cc4f542c7807a3f5c0b08fd884ab5d7c107c0010e89078600084371fa2374402b807283bf5d7c7ec803d1fae00040ef8437087a3f447ee8dd10a6605944c041df9fb200f47eb81df1fa6149402d85451fb6173c2b587e5221e3e0a0efcfd9007a3f5c0ef8fd9007a3f5c218840b2ebe3cec2a985a51f06175c0078bb3199e30441c483131031077e0b08fd9007a3f5c218975f00b627ac0b28dd082c3175c7c1403d807a49a20a3c44b1ba100f601e8001028e13142804147828e10a401e800122723f4c7ec85251faa05847ed84c90a0105861e4805b097e3e0a0a3c4fb007b000401e8fd3098e56b201ed269007a3744069c16520e900f624e8fd50972128c4288e891f0601847ec847d0a4a000479d80d3086a3f7401e85e11ba100f67c18f3b03a2037c02d8001026204dc0b991ed25123edc7e5803d28ba0a5c37886ed22161c4c5c682c723ee3f3c4e18fc881a70f2402d84bf1246034c7ed87b30ae213242e390a303ce046e8fb8f6280b7016c7c1410d81c6139404840ad8c2e3f4a04ac1df0f45016e0ac80011ba2016c79d815b22b23bba036c48f1985016e6e880011fb205840378eee800300044394059858e1ff2000c1471fb63e0c0ea89d71fae174c25a80ad01ba01ec02d84e30f9a1f2c3e886ef0e6e0164107820b01220564000803d04aa3edc6e887491f960bc404a405980da3bbc7c18059018606840d2880a80b7275c7eb848f00b63f42036c9d71fae051c7ed8f830ba612d405680dd007606b41498fd100b6583c048405b80b2275c7eb80c708fa120c9ff8fd480b3051c02c86790ae21624439805b00b204340d081110186065c08d8fcf028e3f6c0f089d71fae03746e88f830ba601b41d181ad04223bbc0ac8049070504367c189d71fae051c7ed84b500b2037406185d303aa043479d85b10ff61cec105815f1fb10a4e247960f245901b60a38fdb03aa275c7eb85d300f612d405680dd0e621cec3f987d50b66138c36184831fbe3f5431f89ef00da200c0308fd2821b04340ea81570b6205643fd873b04150a3e07f8f3a828f37442bf839f1fa202b44eb8fd701ba03c407582931f963a247c18fd30a8a3f6479d85d703a2278c7778049028e1bc437987130fca1cdc8fb856b146e3d8c29281a12941051e02c867713ae3f5c916927f034206941478f631f925b7c0a3457f9ba23e0c1498fd30a8a3f640af8f3a85270e7c7e880eb1d1200fc4eb8fd7091e185c3d787bd0dde0a4a2b9c10d24a90e7e4eb8fd7073e12cc7e985731ba23f3c05680f1088e3f2c1dc8f83074632321cfc39f0ae7374402c86770cf202fc026857f0aa20f3c2b9457f9f0603ac744804d00b219dc33c80ad13ae3f5c05f810d0a8a) (q (ReplayFast.packedGroup 6 0x3c77781ad002500f6007806d1d123744023803d009e3f4425084470219013e04a81a1007a0f5426680911ec6013c7ed81db001e3bbc07e806d1d123f6402d920b0e0a1c740c1857108f6127c7eb88411f0502560368e891ba2011c0278fdb01223d8c7ec800f1dde016c00080a7093e12847eb8fd1086e173c294856b001e3bbc07e805b0fc61c1c056920a807b01b47448dd1008e3f640078eef00023f4c01e80a708fa127c2508fd7012a3f4201ec04f1fb63f647e9800f1dde02447b180fd00da3a2402d81a1007a02c47e8404f801e3bbc0488f63009e02b60d18f82809f01b474480ad009e028c0078eef01fe3f62027c06d1d1202b42508fd1000202bc02780a4815b01b474480ad015f011c6e840ad815e3f440368e890002029c027c1a11f06003c7778fd901223d8c07e805b24161c240e788411fae02b40f5804e815f01b40588e88812b025447d409180da3a24044800101663f6c267858303ce036c04881a12912066c00e8111014a4ac440f93d4812302447eb8fd900da3a240598fdb099e160ca008fd1001e3bbc2948043015e3cec7c185d7154502be0598fdb001e042ca48806d1d1202cc7ed890f1f0606fc2c1819f099e50047e881e70002022406d80911fae3f6402380af08fa04a414289e9103e190a094c437001e3bbc294804307860f541f18fd302131e9c3e78b8a815f01b47448fd901223f5c0598fdb1f06175c2c184cf28023f4421b800f1dde14a402d8b6f27e60f0c0578fd2816702447eb8fd900b6173c0598f8303aa039c105873b0faa04a47e8810920b904a607385cf00b60754105873b0faa10dc82e40ff89423f4429d8529152502ce0368e8901223f5c6e88fd90b9e12d40078eef03424a5423e84a11fa2010c29484370166138c3e787a707d102ce0488fd701ce3e0a048c06d1d12127c04881a10251024607f8585000201b474480b3093e024460a8128812300040368e89093e224c0488129a52a3742048c0ff000201b474480b31fb6127c7ec8089239e3e0c0ea81291ba20b140239189006e0a2c13d821509e23f2413a9647012104a62e8800f1dde016c1e183d107aa3f447e98529085a02ba07fc00100da3a240598fdb093e13147ec800f1dde016ca00908308f63f447e983c31f0614a421684be8167127c2c181e704e222b40198021037e1e0c05492b9210245b2036cfd9001e3bbc045803b1f06037c0d6806d00263f6c0598f630b0641cc7e8852901fe3cec48285c91b2503fe2c180ff121d02ce7c1806d1fb6003c77781ad00263f6402781eb015a1c2405940ad8e6a02b2037c3d5099a429c037948922060662037d30d011200c400e8111187501b66e8800f1dde00ec7ec805b0002037c0ea81ad0ba248ec009820b08fa01bc39a8fd1228e24f47e9844b099a13fa009cdd100260004bc8806c821b0f44a18908280db3f5c7e980131fb201b41e8810d1f0501b600980011ba201b4214976680db004c0078eef00763f5c7ea8dd100024a74bc88fd280273f5c7e88013086e3f62009cfd71fa2016c0078eef1fb248b4378870901c614a4905801300d9046e2a2816e821b12cc0078eef007610c408684831faa11f4071805b0bae47ec3e88737041644cc0ea8f6304e23f6a058c001001e046c25083d1089204a47eb8fd901124a7c9b3805b02563f6c2e784b5027e420c05885530c8613c48ce82530032054c504413f9fb6003c777805b0ae2268c8e78d5d17263cec1d9928082570004250936707a24a7c00782710c9104a608d84a1098a41cc22785f50a022ccc5b8411ba5d64c1a084c42903bd03febc0819e802f3cec0e8800f1dde03ec02e81ad01be00ec040805b000235046a1946d13c61c4438990a30b921bbc38387350dc604b4095847d090e14947e8804d08a21024b2b83c31fb608d400b40b3801e3bbc0d180fd00b63f649058dd100de3f42056c001112613140078eef0e4247ac0568fcb10be0b7c70f40ad801e3bbc07e81cf0e42060c2b88001112602447ef805b01ca082c7ec90731fa2003c77780fd00b6013c90585d10e0a3f6c3d6854503ca3f4a048c05b05c20bb47e580451f9d01be1e8804d08a2519a027cdd1001e05bc79d8eef01fa016c83a8fd1241648ac382404581ca473201ec93d2bde482a007c04f007a003c79d92690206104a007cdd1012201bc007804f007a3e0c7eb80e71fa2095402281051ec6172402d91f70e321f54275406f8122041c019801d005600c40378fd3187641da022c109020e00cc0378fd3009e3f447ec8429086e10ec0224091809e00f46e88049287d01be037804f24d101be01e806f1d1202440b08f3a81230524000803d00de3a24ac5840b009e3f44007805b0aa616e42e08009055642047b181291fad01be205803d001e172402d806f1e76154c2dc85c10ea63e0c7b181f1226501be01e92871ba1013e02780b91fad013e0278fd31fb2016c00084b3086202443e58dd100de3cec7c181d1029902460278fd31fb247ec7c1404f9ba2015c000844700e501167eb8fdd098e428201ecfd9001e00f4744809100b602cc7e880451fae3e0c0dd8f63039e17240d080e704161cd46e8873b0faa451c39884370bca03fc056804f2106138c23f8fd481ff016c0228fd7007a3a247c181bb1ec6073c00785c90342039c1058dd10e661c7c00085711142) (ReplayFast.packedGroup 6 0x20a411f8384812b2f8c04a8bd12b1a0064ab188bd014f2e244758bab069a0dfc32794c70c8659b42d2826f044a00dc6cb952517350256ac6801917c615c433e88eb259e20a404a8385047e1524934409597c64b3c41485712b1a19f404a91950709025651d8be3259e20a4ac680190ae219f44758bab070a08fc1208979138207e4a858b88810713dc880406da09e2e2202dca891595013e34083b0808f0bd41bf941e80874dc459c403f8cb20c9a01ecfe920921824821401182a605ba007cfeb0c0a4112003d0990d5a1a4c3678007001e0044b0a400f800e003c3aa85f502a211649bd8860801f001c3498a87001e154c2a885f30a360fdcb8e8a46801f1ab400781690bea012c89480c302ad005e024816b0285003e003845b150e5bd422c83f713a62bf4349800f1fee146c087400f88b20fdc22d84c90a0202fc5ad88610a7e426c2fa40078d26001c00791032582146c2c38a330216426c44785f28027376c5838e34801f107c20d800e8023054c19f400f8be6176c61940078832106c34996f50a8a14f42fa975d000e171c064800f2bba2272007c00f02d9001e003800f888e17ca003c53d2d8e1a4c20f975d0bea150c2a2800708ba2184aee816c800f41ec2f940019f060004008801317963a22000c00700223f5c2e980e7007a3f5425d800f1dde10a40008fd100860f1c23f84e30f9e1e9c4798fd8800300040a78fd2800310a400880131d12001c7eb85d301ce075401e8fd500b600041e480171fa23f6419d87b3228e1cdc3e7803f2079005e01e8fd50792001c0088fd70ba6039c25d847f09c61f3c8a3833a802b121c6b740119fb202e47e8803d1faa0f1c0078eef0a52001c0088f63008e374400a81e3002e15c4a72819f009e10ec7ee836f275e072a027c0071fb200f402d8001097e225c7e94047807a3f5405c8fd1000e37440078eef0a520f1c02d8429089612fc7e9401781723f440038fd9001e3bbc29485d100b6005c3f08047085215aa023cfd9002e1f840078eef007a3f5400380b91fa212ec29485d1078e016c00088430ad61fd421687bd1fa6118426391c8802f00f47ea80070fe6210a008c0fd034615d44e492851241001e6e88fdb007a3f5400384b91fa612c47eb800f089600447e88545002b003c7778fd90a5200f47ea805b1e7605bc07d9405015e3a22008c11b20e9001e7ed80071ba200447eb801300da3a22008cdd1002241e47e840119fb2001c6e88fdb007a3f542168fd3015a3a242a28016800f37440038fdf009e3f3c7ec8fdb007a3f540078eef00020054041804713de0d6c0f381eb1ec605bc07e81a3002241d47e883c713920f9c3d5870c8023003c7778fdb000e3f7c000804f1f9e0054041804713de0d6c0f38f63034603f40f58f3b03a63f6402d8fd70026175c4208e8901a63f440088fd281073f6c0308fd300ba166200acfdb001e039c06f80e51fae3a247e58083002a4ebc0f391570451011e7ed80071fbe135c0278fcf03a63f6401e8fd50102003c777805b0002452437d88030f4e1bbc39880b11d12020c02380950342068c0538f6308fa079c06d82e11f960e8c10885c90bae01cc7eb907108a23f4c47d8fd0812b074c01e8fd50102200c39891490f4e016c9078045207a17247e58fd71cb2114404a8fd08163074c0078eef00b606b40099299008a08241458fcb07420c1a003c0071fa202c474480b9002502c60038fd11fb6000405884291ba201b47eb84c923ae46e425180b2816337440038fd1009e3f3c16c8fd91fb6003c00080111fa601840588fd70992475c8dc84a308a202ce1ba908109f902c60e9803d1faa020402d800101ce175c766920f0faa00fe0d0803f253d0046223854515f5001e7ec803d1faa003c777805b07ba14a46e8801100ba001c0308f3b1fa602bc74480ad016211fc7eb853b0896250a058c03d1faa0f1c0078eef0086016c1f187a30f521e843858461025a15c40d081a329ca3d8a057c4871cfd004601e8fd50102013c7e781d305b237440078eef002202b474480df090e5ca437d40ad88524fb2008cfd9009e3f3c6e883dd0022039c06f80e51fae3a247e593af1fba02543d187ad085e3f4c225908b0bf5025601e8fd5078e003c1f38eee802300f47ea808103a60b646e883c7001e3bbc294804300b6452437d92a30e121e9c8aa873107c611f42438e89008e4a548c481a1051601149058fcb00224d543198fc8809f37440078eef1fb202547e885291fb600f47ea805b0002013c7ef9093103e3a2404284871cfe03f47b1404f801e3bbc04a8fd100863f6c0f68001009e132442e8fc9007a3f5416980ad103602140418f6303860bfc7448853090e48ca056c03d1faa3f247e880011f9602b422a913b1f6e4ccc3ad87c323922502056cfc905a63f647e88fdd087602b47e9844b015502b621786012ab1025605c804f9ba2004c7448fd91fae175c0738fdb007a3f540078eef00da02547e9804f1fa211fc08480ae809f3f647eb80011fb6004c7448083103e3f7c03680e70bae02547e9803d1faa0f240568fdd08a6013a057c47f11f502b60569330809f004c02740ada28e1f3c8fd40958002020c40f8fdf03da00f47ea84d301b60b1416f8fcb01d21f4c3dc87f91fa219541e78447247901b67ec800f085210c4a02811b1fa5013e9f68e888027))) (q (ReplayFast.packedGroup 6 0x14c48c192c6810702ac0f88b0d16421a14041976723ba17e20f8c1ff15da2c8487489ad03e22b5a041c6b30b261574a8f869d29c6209c08b87d9168a36c468183dd010508d6590823515950916314864f21860914301963d163908d60ff8aed15ae07c44d6837f06260d0436696e10b4a521c4c695ff109205241188771274a17e408b8e8a83ff08d40ff90e904e107fe0ff823484e32c3413b8aca846b28745658271046a09dc58692eb117a045c58a859704a907fe0ff89ac84ef09c411a86d11b824f7c50e8e1d15c509d61f080aa84e34654681827125ce2c52138c6d127be2b8c8ca8dc11a062874074958d16190956aec8ad6846b1ac459042298b3a0a5c14c95968433287458f8acb024208a410c8b0c845328745658953163d086650e8ad7082a033c2b48211828e18e2105c007015507fe1b9815908ca53fc1a241f182462c340f8948717462122091c123040a2c641d0815915960cfc51c9483163d07c62d28123040a2c641d0815925d649a42f2833f0b9641e48d09754824707c458c812303fe2c345718e7911b216a458a41f186fe07c458692eb1596045ca6f41f183e22c540ac859304062c7caaa8aca84070e849a341ff8b92048c5868e790b4a16a458a9473247228740bb93c70b3a1e5c3948d4d2b0907c62dc81e5143a55fc565412386fe1a342928b1900ca08142ad93210b4a16a458a851b03ca287409193c70f2e1e7439488011775079696192c107022b8a0f0c6892aba0dfc11888a30dc9077e032866319fd076e44e8d84839f02c412741bf86022b0c2f8919d27ad066e36c8b20830728c456c41818d9e26da0b0cd2d06fa32da0a7cb970371053623e8018828f0fec4df40078c76001a09fc1bd2df904b628a92ec8257056c4f1412980aa0602087d6850be904367b986f91f3d042e6138b0b178e567c5b041098d16507a082c5a30c96203207fd1092336512a07ecd5f086a356a074c17d0631039e1c9889481a716840ff40b986da0b0c5a580a104fa00da059c29d065102b632b827081272e241258aca81231a5c049801880b301645f18b9b01220e1c5c4409197122f8c056805901721a145cd80911792029c5e885090cfa034c2ae80ab00da2d5422f80b31b822eac073869b0c5226fc0ec90732e3a1792073c827104a1e1c6d590550cc9034e96795f5104e193c3c3894681732f8c02c8b9b0172190432780d3137e3392069cbe3159601645cd809117920f74069855d01562e2457495a317bd034e0538091087e4b3a05cc45f17c601645cd80a7015a02cc8ca80c117560cc413783750032420c157863f017245f44138787038e05dc97b40b98c52188c51540b397c601645cd80a717a202445e48a3b02fa4a9c3f8878d24b1016605388eb00b20cb42b692b90c9e2f8c04d876d07b24ffc8418677137e52ec2d2854a80b301641b78091179223ac059855d015601b451691090ac2466c4f482230c8e190c5439734815b029c5e8809117922f6457f8095259d01660488bc901661574055805900db531400c405997c61a140568bab01222f24059855d015601b451d80a717a2164c35988eb046201646d6833907ee539c27692a100a2029464c8a0480b302ac59480911792029c5e885930d6619f447288e90c5226fc0ec8b8907ba2ef419c837f27a6104415291b700b220fa059c0a7012202cc4df963907ba4b5410140b396521a5c34f88310f3e02b45d58be301660de45db8aca81672eac1a0900d06fe2e22056c90d00db02445e480a717a22f6457f806d012a2f8a053c091014e02e41b8907f15fe23ac056801901622e6c5f180b30b4a4ca45c440b3815a006405c8be30d0a0244053837120fe2bfc34e88270fb22f245de859f016614ac3388bd9299a20bc40088250ef61f143c388eb01622e6c11f82411596286451d80d309be02ac5c48ae917422f7a069cbd5035a068c17d8496816702445e480ad177a2f8c00c80b911d602c45cd8acb07ba0f842f980ab0c6e02ca05cc091179202b45de859f17c6029c19c9497012222f457f40a797c61ac40488bc9015a2ef42cf867d11ca23a45d580a706722ca482f9497101e20dc40889bf0aba2bfc3e390550f2e2e241ee9283278e58aca43845f05e21ff424a40a797c602b400c88eb01622e6c0538bab0122169493185b915fd029e47580ad003202c45cd823f048218345658be301222f24053855d01565514059cbdf2b462e22053c0ad003209040538be281630cb411f8241032a11e401b40af87ba26fa056d2e708e20c044758a1514be10141f8851b197e1e3c34a87590cf64d8c45d40958a120eea048c0912ebe02aa048c09117b256345de80af0ac602b400c80950d3e20bc40085bb0b4a28ec565850503f62704120823f11d602c45e883bf0066298a058c09117b256345de856309be25645f14095815e0252056c0ad015f26fc1fd95b8815b2e24344958d003202445ec869b104a41545f18095047e00a41208b9b070e4844b6685a514322f4204ac0912b1a2ef45ec859b17c60ce482f409181225634475801924d24bac34a83f30ead0246ac680910da249a4b5285e3148e25f2048cbdf2b1a1a5c47580950a2a4c4c97d96af1eb6041400c83f3006e088c565834125062e241258090812b2f7c34380952b1a19f4475801924d25d7c1f98bb50ad218ac4e0869b14c6) (q (ReplayFast.packedGroup 6 0x152c33c80e685c34dcc349833d05fa0b84950963b24aa4a340ad42e18d9e1a4c35485f126e60cf4546800927522b3c12082bf077a222c895415b8db6353c4c940e78d261b3c9b9833d0cf6147c0ab916701aa039c1de90bd17f50076bb296cb280a01dc03a86e117ca030c00e963b02ae146c829815b015606a44c9415b82b6097c7688eeb02be3af2045c69310124dcc19e82e105f6022a170c5b70282109cb3b851313e1022e34993730116543419e86cf05c2055c06b842705e238fa170c0332542109c3d882d281171b6c9b9833d10120b644c982e10d9e1a4c9ef853b261a0c1c0458e3f24d6309425389ca860f27044ed91770eee1cb471f84272cee1e448818065036e05f44ff824b13990b8636786930d524dcc19e925f079e033426982e10be20b4c173c3b526350b863b4805714b50b66349880926e60cf416c82e12bba32d2170d373067a5b2c6b442d990124dcc19e82e705c20b6405542fd857a0502170d765280a4f743708be51dda002c17082971dbd0b9e17382fb80ee01d4063977285cf02ac173926b0b6e35a2122d6cb04890bc68cc80e685d71b3caf042e19dea002c77986731de108d63e4823485bf4ae45fa42d9980a376a169cc231ad50b1e6de8062858b0bd45b642bd8a2638f20adc7a51f2e3d0c0ad8f0284ab0c4caff837f2842097c40c4245a7ba14ea110c64317f632644a5421998ae221c560864284230c4c8d493a4827f1b3436092fb0a2a04fc47c420586620baa0ffc68903f74334414953f11da1a6a0f9cca1187107c62b2855f19fd06e66f2806283671d8c5e0412384622be2031c179026e520456b8069157a034450e80631596048c58c89ad02821e04046958d160101a609b80d1143a048c58c806903f626b4a408179963e2b5c058cacb02462c64031811710f62c340678d730ac60842034cacb00c6045c0f8813715960344031811702462c640348b0d02f20502034c0d100c604dc03480b103e604e44d6950d043102c600c8b1f2a1a04da034c063022e034450e8123163216743bb872d036605dc0dc880100aa07cc5808069092217742d29239162a16a45904069960208c48668acb01a228740918b190b3a1a0445c806916a62c540588ae283e75cfc45a41379642048c58c8acb00c6045c0688a1d15da554456b40d196421ac409180d107a6018c08b8acb026e340c12a4137807e00a4571403f95ae034409183d300c6045c56583150d6a00fc57690df1a0645dc3b7915d209a09bc060403f9596048c031811716322b5c01f8137161a05e643d9481163d00fe4d68acb0696018c08b8123163200fc3bc883120da202458f40d180c6045c5658123163203445718ad702f226b401f8779106241b458f82fd15da0dcc0918b191596018c08b89ad05fa4c6c576417982462c645658063022e034409b8b0d10f62c7c0328ad715c61ad401f876f0ee245743cb948115da0dec4dc904d2bb20e941488abc81a3018c08b8acb02462c640688aed16422b5c9d2837f0ede4154a4396cd0b4a2522068c12306de4c6c58f8b2102f217fc06892ce82f3048c1b7931b163e018c58c8137135a3204068c8270ee2018c08b81f11595018e9758acb02462c645868179163e17fc8a78a1d00c62bb456b904f286e209c41882310f0e1e7c00c932701a22b5c56581231632453c50e8767162a17e41ee916a80c72b5c586812302f22c7c2ff86890d3a209c3f587d90f0e2b2c58c914f143a0dcc5908063038a2c540bb819110422b8a0bcc00702f107c69d28ad681a32b8c0688abc83cb17549d24179959605e4a408aed161a048c58c8b2103ca287410081272a5a2b5a0f2cb2102f25204576812316322c34055855700ca07c40f28b150b5239e456b41e5a9022bb456b8e790b4a07920f8cb2102462c64a408aed15961a4c05588b7116607dc1038ad706fe07c458a851b28362b8c1cb8af5157616942c38fa1220613ec8e0814913723aac6b88297157907c61bf868d06261a042d490e311c257fca10881909ba0a64a0b417982462c644d68179040a07ec5768809143905e605589ad161a2b2c092812302f22c62091c083044207c458a81ff15da2b5c58f8a1d116e2b2c590824503e6045c0914221964207fc5768ad703e22c54346837f0d9a020c50e88b7159607cc58692eb0bce045c37541f38d021a341bf86b10a12219c48d81270ede1dc4a96820f20aa08843cb81f303fa4394a7d83a50b5e181ca0741cfa6f6073a0c0c6cd0301011e3468046808b074c02242b58c264322155d45505790a961fd8aee825f0dbc097429d86de1f5a11ac5a304690a4e2c99266851f164cb5e427d94921d9a13dd6c917a509de02c8be0849b196c12640978d2a025a138d385195102d62d080b4846b192c24d41f195962c8456b8083143a07fc5768235161a246c09381f0846b2c8456b81ff15da4bec08b93a503e309143b78b1f20aa1b341a14123a5d62c32041c1f1161a020c4d681ff15da2c840918ad68107020c11a9483163e2c840ff8aed15962b5c122811702de05246b8823100d9091656b8313274a033c3b790550ef60914a7d4083846a520c58f81f1161a2c840ff8aed01561574041817315ae05241bf95131595020e9f680ab15ae09c458a8083159509c60ff8aed03e22c34aa3882520aa209c3ec855d164227cc580859f07c2) (ReplayFast.packedGroup 6 0x4d64c18027057e01f403d8135112224d436692bf1226235ca3c878b0e5a472c49792fb027e045c49485a3036d04d609a818793c2073a09ac983026a176463c413580fa01fc97b878b0e5a23a4013807d00f6227c8e5895f25f6242408b8526813b1b344b84083857e24e201fc5eb0a7614dc8dc90730bce4a3436f402793060afc0418939004e00fc4bb88c912062f641bf8313167a22c201fc027127200fc09a88c71202237c04e8313167a22ba09ac90913120dfc03e808125ae45ecb66409d92020dfc4b64067824a2ea201fc03f004e09f449c8079013a01944b88067119902760c88ca506de145414e8539134605fa033c067131223a44aa86b10d02192c4074067810201ec3e38989121223a44aa837f0d1a1a0432586c9093246da01fc027119a247c0338989127201f403f83530f0e1e5cb4d803e80cf019c04e837f070e244a04ec8f706fa23d2033c027119e249403e807f11e246bc45f402786ea0274040807b004e00a403f8e952d72062c753402783ce00a409a806701b2035c268839b004e11ac0cf406780ce00a41cb807b013a01fc014818b1d25019e3498029026a18fc03392cd004e4cdc70c867a804f079c0148135013a01f4040807b1ce639d473386c3004e0b8a033c1e7005218fc04e837500fa01ec15496b900ce39cc73a81c91cce1b0c08b82dc80cf0dd46c784f1013a01e40c381cb006e015403342a9826a0f648418ff703cf04d404e869305ca035c0f381eb0dbe239c15442e5826a00a404e8adb0d261b7c99b85810cf504d604e8375026a06440e342dd924a063e16e88f0826b0cc409a418b831e24e209ac09d06ea01f403d807f127204d473196b9031e399a09ac939013a020403d807f031604d474a92cd1d4e063e4c4837d123d04d66c9929118c2146c04e818f004e01e409a82e504fe0c8472642e586ea0b049a181ca826b161c23c8375039604d450c82d304fe13c484282c10d222272171c92512da259495387f10f1a028ea3c88f0813b027403e808112e224e44c4896925ae16a43f7884d05c5027604e8989127201f403f8815123e4bdc3c6884f258216949088908813b027405181911272247c4c4807d00fe4bdc3c6884f25221694171d4871211028e051897100fa020403f89391312247c4b485a725ed063603e807f22ba0634498896d25ee24620c6d15d21aa01f4040807f25ae15f4968892481470cb404ec2e31b260274051818d143211dc1138e4c831b364c051818d1b26067e0cf90830d2651442aa8b0501ae38620c6c0a305f6027403c818d169a00da171c079013a028c06085f90bea09fc1e8863b10ee1022041d709057e23a4a7f836f2dc2169403e807f0106231446188cf11821a34b2a408380fa01fc041891311ea2494af188a88107532411b808285bb4b8ca3c42bf803a260a138c64b16e5027e25284ad013e0b72130c609042d06ee004975f001a49a497591bb2b1a0fcc0dd8195020e42a46458423186506ee9bd8b9314da00da09dc2f7015504ce86f827680e3154c622854e801b144c29b827102765d7c874800d004e0024289853900e214d409981bb110a1a5413091c70eae0bca138c13b2ebe43a400680270012144c29c80710a6a06ec4428549047e3402130c0090a261a54bb08307064106ee1a381bb04e20b9413085691bf909c61cb83471be506ee1cb83472ce637ca09dc5130a6a04cc004800d0a7243a409d81bb110a0bc20ddc513158904ee004802305e20f3cb1d867712c6597c98a407180e203ac0e34027a4d243a497585130d2638f41e7813305fa54d444e9705036500368748513010a5a04975813b026606ec006869324d215441e78037113a0baa006d0e9004e0d140064027a5d604cc042813b21d25a049348791004e0a0413f8321006e0b8c13896111865009e874968125d61e448ca8085027600240dd975f0a260afc32386432d16218c2a68ac1004e1704173400da5d604cc042813b00121b040dd90e92d02144c3698319057e191c4bf86430606364c00686952136025a18cc0090d821b4c9758133010a04ec8b4828104fe0ee41908037054e58446804307a136355a17ec0090d810b4e8d182c2805700b401582d285f700d413f82d885e300dc434969885d74d8c4bf42e78b7221b2171c2dd0c8e021c01b84030b6e0fbcaab42dd8112290216cc6430a5a191a169c03726f204f2155c9e5134107c635e90df0ef20c541958ae5046e2d0a0d7c32504ed056e34a8a8a81cf0e441b14093ae06519415d401d80c60bac16e801c8117024c5ef401d901200749b9833d022e4bac0d840518a36414a00ec69310124dcc19e801d04ba522c12c912128aa096ca32801f006200d43b4838f018a035406c807502ae109c2a885530a0e146c2d28051055606bc36d808a814b2c9459383871659022e4e089db13220c8c4d94051814a002415d401d8d2620249b9833d05b2022c17e801d01ce056c0289373067a1a4c17e86cf0d5217c498d837105c630ac055415ba6e60cf434982fd003a0b4c173937281cf4dcc19e869305fa007407382f1060a0b84b1d815b0a36144c06b916103e2353ca728c4683e3264c36d81eb1af6179453e970703e23caa178d373067a1a4c17e801d01ce4664170815bac76055c28d905302b50b8628f93e281cf4dcc19e869305fa007416982e10aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x58bc33e828b19ee0ccc6188a9b2df2049c04d82b318e50aa65e88a9b05520adcb6489c4856f0aa41f08019048208fc4b5897914010aa6ac6801904620aa46188a79056e346a1f0ca9b17a2346c08d8ca72afe30c21eccd0f1a3630c454d811b194e2f44aa88117024e4bac67b411b803a34645e8801d227a346c358868502360cce00c8231186229ec0fd9371101a0aa403186310c5a02ac5748d1482372f446188a9b023626fc451840107ee08c467b80ab0aba50da08dc3130246046c67b42a989022daa14ec6550f261fe414e82a900be0cca1e9c26f0c86193ca74882b19290f2e4688642879351b494d86e2878f10dc05542ffa7da0bfa1e2d37b06da0f0e0148052877f4dec01c43bd99c62f62091c12326e10eee5308cd685ef1a5c048863d05ed0ed634b832526e21de4606945887670c743df435d810a0dbc00c85f904320fc4143835d11010bc62ae82f0876308c41cfd17319d60caa1cdc09b007d0e36a1b8d11232100f651e94f314c9003e007803c870b1a7c1c1c8270ee2029a1c0c0d31b622a6a1b9cb63144e0d6e2ae80d286af518490c85f286a72b7c1c6434f81f60b72053c697014d0d3631481d9138d0d0e0018a66814f029c02c433d91364bea19dc65305b90ca688485f4801f003c30186011fc507d69328b86832b0654140864703ea4c12171d4fb290e130c1bf83130f3e1de437483a5074e54fc86180e503aa0b8a193c36f13d10c8e33c931486331c54310430783a60b2c0228737052d0bf61f985f8802b5afc00a85f285f7422cbb485fa85ef043c8cd42f396ca0062178c56319fd009e013922485d7009cbb842e7804e483a05ec02701790b960138ecc85c7009c6ac42dd804e2572161c0270df90afe01384e68553009c9fc42a3804e1daa14fc027223d0a760138702852f009c8ec425d804e1bea12bc027100508ae7e0901083cf326457e84cb1a6216d20e7c59722ba43541a74093a8aa024a0e4c25704ba08ac8a541afa5f64c4c46a810710f106ae349851d0aa1067e3308cb8831f11bc50a418d973a329a0a6c14d19ee1564a1b414d828e4dc208dc1270a2104369b88c3080ef049c108406b86de53fa01cc00900a500161ea80890886001400ac7570be9001624e96d280074fb475280150186037407980f1204a3fe408d814d02b201ac03b816500723e7c7a490290bae3a9400181a1021a1d4c0378571203e12c424180050f9a423a002c7bd0dde11840028b7e800707449458a370006484a03bc015029a01ac08d8f9f01e203cc9f68ea51e1601dc39792990de21c4c0c6946d1e9106367528f0b25321bcc39b9025205227540ea85452059053608d801501e23fe406380c527da3a9403a86e1003e00847e284270bfa085c89780008237406c00a80f3204a40a4051c431015501de7fc8ea500730a2c14b93bb23363f1200ac07700e65d9c02490151e16046c8168015203640a41e281590a5210b425f8f9e802b046c8168073009200e4bb391dd00ee4fb400a81a1014500560ac90151e1640a42948ea51f3e1cbc0ea85d11ade4a2c00a847d18020534145901f2106131c4a792f91529028e08d80730092477401c802100ee4fb405184270bbe40a47e28ea50bfa000410b8ff9205a05647cf816f03aa17440aa928b10be3fb208dc073009201dc0c6811b20350636bb39015205204fe21680aa814701cc02493ed0386068406c807300923c2cbb3901500364fb4752813f2036063481280a3098a40b480f8487031e1bc43718f9e831f451c49e9028831b5d9c80a818b885602aa09fc4af202a3a9426684c7203e409460083c7245a1bb43d08462826b17d45dc863c816318f42f88456814f26f40d740a3899206aa04ec68d2939020e2af80aa80ff19fc91b407d977e28f40468b2a80f3093c118832b064a045c188827b007f073c3b64027804e01e403182b912f600fcb1c869b0c6226fc05583f707da0b64b818a8680f72e7c8f18a86807f009c03c8063014e2424344869b004e01f403f8631114626fc055823107ee051ca64819f12aa257c466864b0b3e00fc4c44079904e1dc4394802711d2242403c88cd2b3e02c203cc02700fa01eca9f823100320cc4974889f2396257a029c2810136088201fc0270d6219f403d807f0545009e15f8939004e014c4664027804e0afc09b4027804e08dc474402785ea04fc4c1802700fa01ec03f829f0eba1d84866872d2556020c8e580790656240c47e8117013a4bec01f408385ea01ec03f829f0ebe1e6c469835711e1020611b806280f30c4c03d807f05ea08dc1e5405380a625c4004818e80a704fc2ce82bf0146260c013807900fa020403d808312da24fc47892ab04021cac393872d0fd2433486a818d0f3a141c284857b06da25942d286932b1e153c48894e50f024e94a9f83a910fe045c11882ef0a76054c16183cf00a60bc2041c07d0102020c955872721aa4b5c4b480a3826a23c4484818b026a0afc49f81c9014625da0e4d2ab0e5643349d2891b022e4bec4b240a3814604d4492836d031f53fc4c1418b804e04d445340a3826a009c453813501464bec08b818e814704d403e807b12ca028c3c5872d239623c2051c0a3026b0afc49c813500fa01fc09f92ab0e4e457497b818b033f073c48f418b80fa01fc09a813f25561c9c8ae92f713c2247a09fc027113d) (ReplayFast.packedGroup 6 0x2ac41e8bfd021a144c1a080d0821b429c30d84cd0c8103f606792690be20fcc00d8697015603f49bd81d712f21454274909b023e0d04853810d205103f606792690be20fcc00d81870156465436892eb2a860ac49bd8979044e047c5c190a71c6a03f40478db883af4dec16c822512f1006e00f801b0042101c2224187a1d256340678697015600340c38dc109f6076c2f881d7044a089c37083452ca6190c533930d0e2e49e20edc1871b821a5c055853b13360d140f04187801a5634067869701560d1c0c381db0a76266c0f0d3dd1bf9076e27d834701560fcc2f881d7044a089c37096530c860b644c38a6709a2429a0ebc4070485061e006958d019e49a41f984070486033c2f88697068e4dec11282230dc20c24096864305b224547fc864f04a22b441cc819a81a75b24853851303b5033e0eb80410bf20f7457c88a301560784614820511462be405585f907ba075c02081e1040620bc400882520aa209c3f587870ee2034c34b820905e233fc13b895b030e033a104c01905e62be42fc8dc1193e53eca43864f0b4a190c320826f093a12842f48f572d3a1afc08b81c7274a0d745ca420591462be405585f907ba075c02081e11a15080e8be86450d3507862ae86e71ac5075e00c85f5060211c4069833104fa321c116851b10ae2fcc52840d38156228c57c869704ee080cb1c869b104a1dec418879f20aa209c3b885f90032033c2c780d30aba0bc45498d0b25ce5cf40eb8d05040a327ca7d81e12cea4f1c328833a840b25f4b149073148d075e68585fd03ae0b8c635890d193d034e3ec877115f217e41ee937b0032228c0698a93155e0e041028373040f567c03140d391460c4c3b88af926f600640698d0b03ae2c3463595a701362d8a101cc2906b6293a0ffca29147d077e5ec953f03be29320fbcbcd2a7e30b20f3c0411b6233fc92d81e72cba2d9c11b8bcc83cf36c467f925b148906be05583451811043605581370219063695994ab0d1230b42208c20830f16a499485910b525b3492d895925fa16ec1c583892de2138417282970f8644b48f592d70af2143c2314137815604dc1788af90dc204b4001816b25d504de09b812d0d2e05c61a08002826f5c3c2f9412d8156047e318806282231a5c1a2816902d6056403182770c623cb47da8f551d6e1a6401d81ad01be0744413886b04121dc4acf85ee821b38046fe84351bed0406b9a856680cf17d49bd86750cf2161430c9652805f043c9bd8041021a019cb5b860d005e215c180818302020442017c067030e4dec08796b70be600bc8608c3b001a06ba088c06928c100be017803680cf019c35f85f5021e17cc9bd8ac3025a0444b5f80692542047c01b96532336269c1b090bf050658f41ce92792e421b441d684fb01560d0c00080630c62098c7c78d22823f17d456192a1025a17cc106888f0d2a426a088c12d260a1c8c323858d0d2a1e12086c069150d040631f927902221632068c67b213621a41908b8502e101a615a871480cf112436786bf29fe424405585f30bea2ff4a2a806901a2019c8ee883c80cf043c2f985f5018a031c64c8bfb1c8e59b442b822500ce1022068c4fb03ce215a034c0ab00c626ac48a811d14cd019e23c937b06790106020801d021901066538bd100d20104874810d041630c468d806702020dfc18983a100d210a467b855701a22cf45b5833119c213ec3a18ccb207258dcbb38e2a8203343c033c10d074201a4b7097090b4a0634a1040419a3601042e481f718622804020811f1a35010661880411a36043468786cd047223fa020c04100ce33da020cd1b008230ba033c067026e08dc569810d0d9a28040808d1a826f04343668a01024a346c19582391861019e09b806683ef0104618414d86260dfc3b9413784060432080c2392a01019e5008d1b02022cd45b48067023f35345d441019a3601a4618800d008102f659e806280830194189837f017a04dc4fa80410efa1e5c424967521860e941d39487059216ac2e882dd020203eca61404186fe1ac4340806903421dc43c388112a7e4e940208231023e05341d282ef053226cc1ba82bb2a620a044ed414d840e07dc18987990f2a1e743bf9055100259d486194fb290e27dcb7882d7053d01069d2811f2a7e0104118887106fe1a34189810d1cf20b441d385ad043e1e643bf9675004e142c8b285ed2e0a27fa09bcba9024a33da05ec37f12ce33fc4fe9501024a1dbc3b8820f20aa1e5ca7d9487074a0e9c16b81d50986039405e4067966a2d744d9806716d1046e11b82f50d020c3c837410d821a346465381371862046c0c68d1b03c22f4208dcd190d1204346538069066200a400c8bd118e608c418981ff0ea20dec82d8789245e0f4c68d410d97a201a468c810d00da08c46e08d0f029a30c2086c11b16d601a468c8bd10156034411b86310219046e68c806906620064120823f0462346c4b58bd1005237046398d0f1a2e2bcc314811a83af45f4413878706a1046e2ac8a8319ed03fe32382d907a211d401080ff0bf101a6034811b031a329c68d8bd118622dac5e1806280d30aa41ec80690d9a3462034d2bf0236329c03482a91a3101a6af08d1b17a230c454d8c73137a01a468a868d06f6075c125820f03460b42154c11b194e0aa45e88d1b18622e740f042a9a6f62f441548d1b0d62)) (q (ReplayFast.packedGroup 6 0x2bca0d4c04300060efc0cc80190462016451783b7104e23746354199835201b4021937b07ea026c0ec86290462016400181988353000c34b863d00c602ac31880590086000c2fa8a2304620efc0ccc3b7104e1dc41cf418d81ca0c1a082c45f1429010e02c80032b7e010c105810513b9010e00195bf00c6010c11b869726e20edc5278c43104e04143b8818d04e60caa082c6b100c6010c11b80030cfa06649b881fb1662041459d419980062bac5278c1f1a2256ba021c0030332006411889df0085066600180630d2e02445b98a27031a08c415c81371eb906361fa863d1445040668895a31a3903f65b982f51965036659c80cf85ea301a03dc36d060a220c1c8819306c9019e88482328007018c34b807b0156006c318800305e2019c1a080fd04ed019e03d801b00d2019c08783570be60f74001806300f602ac318801b05e21a7c4129055104e1f6406783cb0c9e03640df81e681b301ec0018063015618c400d82f10d3e209c3b880cf04624dec08040678006018c03d80ab0c62006c178869f104e1dc4067823126f6019c06c81018136029a06cc0cf00ce000c031807b015618c400d82f10d3e209c3b8823101b2184495c80a681b3000c03d84fb019e019c120823f0be21a54628811127da422c249809585c20c82033c0cf0be2000c031807b015618c400d82f10d3e209c3f5806500ce036412681bf008202544fd919b0486292c3218647044e0a0c308845f17e6141c2bb857d0b4a05dc9c1883b238205540f783ab14dd0256067823100f602ac00d800301b206fc02080951c82093495085f100c618c4178869f104e1fac3b8818d233a466c02581010c22190422f819902ee353a0ccc065254e15ec67f85a903ed04066a781990186040204ac0630c620bc434f88270ee206a40ed80951525076e178869f104e1dc40ef41a983fe294a0c6c07b0036033c72080d9037e093495085f10006018c05586310462190c32786110202030c0cc818d035202ac00d82f1070a0dac1b2836706f20c441cc83b5147d063652e914d0221040628191dd022103660679109254217c4001806300f602ac31880d90202190c308860f0c8e13ec00d80ab05e21a7c413806504624dec0c6836b1e5e19e48d28110831b09441c681da8203033c8cd804b044a467406c800300f613ec95085f10156006c178806704624dec0318101084a146ca8d832106be0d64142818d05de03dc06d85c52b910636318869f105a1d3c136410189f6044206cc0cf046201ec00d800301560bc4032825100c618c402086b30319000e00186d12156033c034807b0006034c2f892a122120404112919d01b20934255890d0c7e0c84a7b835512f9036606782250da2080c320890d269a03642f385b908f5080e48682888203033c88480030c86191c573865d020222f423d41018da24dec83f85f71a75034e368801b0be6043c8ca83292ca6102424e85ea8007018c03d80ab0c621a5c1a080d300063802069c07b003602ac031863102021574101882d0e9e209c3b886970682033c11885f104f6034c3218611181209b49f6827d162d034e00d80ab00c618c42ae8203104e1dc434b8341046208948ce827d2336207402580d284fb124c053427b8be202ac18482a704f6173432341018d2e0d04031807b015618c40808dfc84f75a2ca1c8c0884a30e3419c40cf843a033a03dc07b00d908a666f887b18f1087ebaf801a841b0644102420b937e0fdc09642099b520102057d181015e199a102c36f102648220fcc5870081078691c804083b719f4408905f2d45075e58b83a5193d06be5f58a96829f341c1258b0e805f0fd41fe83eb006a00ba090c1f90242053a0c3c187172e565a0c3c6bb0e7a5374395872d219a1e741958229075105be0938c3e826f2ca40938b62824705ac9ee411f9b3e15d47074111883a115c05540fd81fa033c08885f10005044607e80cf04621a5c0558111023e40a4809842b0c7a406430a85412a2a19ea08fc0cf00ce08c4b46816e822344c481441018b92033c0a8800100be422c34b80ab20523fd42f891dd22760b2480993ed0c7a037481084ad1d463e74247842b2032184481584b719e2211415f40fd819e08c4b4680d382ea019e34b80cf068a019c3708dfc80f3506c0204067969e006e067801b0dc2033c00d804b00ce090c055811f26f6146403c8697000618f42f88889030e4c4c3348c35132901e60b5853680cf033c11280350036190c03382d90802292a033c01b019e012c03980f3018e4fb4055811f044e00d434b8515130e1a0c8538067026e05c41a183a10221019e5f9863c8037006c975402f844a0b6200dc187019e00bc00d8128805f06ec00d80ab023e00bc2b485631382048c4e7402f8156033c033811f005e006c118869f104e1dc4069943722e601e45fa40d38d2e0d1427d83bd1bf5019e017801b030e033c11888a5153a033c1188697071a09da017c01b030e033c34b84010be618f401794bd135209ea017c24d08021eec95080d3035d006eac680cf24d203f427d85f10156006c5fe883c803702ac08f80cf003649a40eb802f26f608c4033868307061a6a033c3f30eae144ca8d8b8502d900be9bd85f107e60dac434803f2336482416c8643071e019c2b886c1075600bc08041d7a6f603f427d80cf24d217c41f9801b0d2e) (q (ReplayFast.packedGroup 6 0x2fcac681ee817f008cac680bf0b2a066205fc0230d664bac08b8b4904ed02a60188035013f00dc14386430c8e134418b40978052010a011c191004500be014836f07664dec04b80c7013e071441a93d901520d8c05f887d07e200ba05fc24d234204d452385528153093433c8677026a291c2a5409f818e00a41b7846b27b1025e014836f00464dec0e38835012e470404f809901d60c5c1ea83d10221027e1b783b3039a02a4073831f013d025e1b7937b106a008c04b82b5072607ac193823f1c8d025e1b7937b038a20d41d980970f6a191c1ac867b0d2a391a04bc36f26f6071c0e28835017e03b406183b306c60ee418f8d8d012e391a05fc02926f6058c06d80a901ce0e4418f88691c8e08ccae48142804704bc04480bf0192032c0668023031e3704446412f86de1b040b1812f054e063c26b864082c70dbc142973706c904be13d836f0766071c0e28835110221a401b83670036040c097816303da082c075830b082d09ee13d82a5055d0bde15b806685c70104158c28305122232058c4fb03ce02c480e418f83220ac20b8c1bf0cda09da03ec1df043e01f209ac0d7018e033444c40e3972604d2070c0e301c23c020a3cd4d1b8200740ff41019c6e30746d340d39b6a36cc1718db88163408c2ba8f6e80fb2d2403e409182e21ac404840a7a0ce0d1a046c10101a602340a340918162029c048976b031d0bce1fd8be685e30afc0314005a0ea37f483a82ef0d5e082c16c8df7098e0f3c85392eb0a26105c2a2800503f237e4b4089a485df0bbc83a8e0085df4094357820b2052179465780a30a8a406a176c2a9190e0abc0fc80312bf50ba60bb80408157103405542e587be02aa171c43301550b8626d80aa85bb10f405542d9886a02aa15fc62f01550ae621c80aa856f155c05542b58ae2171a159c5710f0501062c480408563162c02042af8b1a0102155c46900810aa62388040854f11dc020419383260102152c47900810a7e2398040852f16f402042898b860102141c5c5008109f62dc804083230644020427b8a420102139c523008109c628d804083930ba40e440e786d6039a095c0df025504360868c3884db4dec1cd42518d1e436a11fc6950c3908ce28b90dc804f01740134229a6f6281204dd37b0135062635a910c80f70dc41408d4b0ada062403d864d19210886340807d1a6d087e10f81850b46066210fc21f0082165c0c2421fa5ce04b42ce8184841b38fc21340d9862a0c4c06c420189be02aa0cad37b0329061e3c3877122e62474917403d8402061a001c003007901f6001807c8417000c50441f1800607c20b0c00302c108160018a728407000c15541ff80061ffa0fdc0031a5107de00194b883df000c53541e7800629620efc00319b9076e001852e81f3000c07c41d9800659ca0ebc003130906fe0018cb68353000c5df4199800633ba0c7c003143d06160018aac82e3000c591414780062de2096c0031a45042e0018d2c8203000c67940ff8006320a06cc00317ed034e0018ab08163000c58140af80062caa053c003157d02460018acc80cf000c684405980063102021c00316e900be210846707b5006e8e7804080330c7c98a400380b2087c048800300ce00bc00d8043066200641188d1718d5000e0338003145d0246021801b06620064118802f190a45cc3bc883100ce010c00d8331003208fc0018063076e0ae4096892b1a0d019e292801b00860cc400c8231005e000c0488dc100b206fc033409180c6024431680678006010c00d833100320edc413877100cd0246021800300360cc400c94550d2e0d0400080c1055e0a9c017839700c62a9c6f98ff11d3e098c807863d0be2115422690072016061480440438d2e000c021834d076e209c3b88091046200bc031827722e626f4ad38b408087087c00d80431b82019405380032b7e00bc03180af0162040401240b1805e417c6388dac815f000c6768d2b04e2417a053c01b00863704017800300c618b44e389df1676051c4ec8c7f1a0a347c325859b0d6a02ba036cbed03ad019e118802f014d010e34b8003012208c4184802f072e343403183410002016402180671fe2098c9b880d880cf00bc0018aab26e2345c5fa404386120e5c0cd8ff1154e092c621402f8036010c036802f06de00a41068067005208146e0836f07ee13cc27694b1233a0862017c04300da1a5c00d937b02160104069802f01624fec0c783f7142e13d43698391064e27ec50340b18216010c0368697003600a49bd800301fe0a1c14291092542466c43083af0096211c3208e4715fa1354058410b808601b400d80290419034e001801b0052317c41387d901a637c42b88771008601b4118975f0006018c085862d2b12280a069c1170d2e006c014937b008601b41b7910901a64fec1fb81cb2c0e285c27a86d3233a241a069c01b0ae2010c036802906de019e07f82870ac1010e00d836f00061a5c014806705ee18f45fd8643021e0bb4443401b8086006c0318043015618c400181990d2e18f40d4930501a61904391817115fa0d22021c04326f60a940cc80030012088413783bf00b207643b7877922ba20c41db89dd15d63d5c85941d9876200620d4c199003208c402c804300060efc0d481d9076e209c3b89173045107660218003077e066400c823100b206fe4ee90b313b2) (ReplayFast.packedGroup 6 0x154004806f02a63684040808706ca58dc93b8d3d0575021e04382790bca05d4277898e810315b4006406f801a00a400489b50aa64c54037832c809302042f2808100060034004802900aa01c403e80190092015c0888545011900660a294a10031023601482ad17b605cc02494a1167d0206038899f001a00a4038800302a65bdc9b586d480fb535c0aa899e80e30034014800300aa03e40a0820b00e2020c1504071801a00a4001805501f205041a38d6d068e082c006800923e201c48fe86d480e33c2427c85e51da63afc2b981e880ab465400640158006019a006c02304ee087c00181f7030a016400a800d008500ae9d286bf0472042a006c1bf01da4e943b887970eee1cb43b7877b20aa576409081ef021654b4107837f0d1a521ca7d9675001a07f41d285af05ae0a6cb6e81b6802b0dac83f8059000609dc0fb821f005609dc05f8059000607dc9d2876f21aa04b4033810b002a0794a698105056d00ae07695d8802b077c10482a905060a2485c8647148e1a54b6f400d84120aa4978400586261a341684003a5d65634934800d002a00ac001975f0be2008c02a807105e600144b780a680e34f740a14055802a5d7c26c81e72c520d1c1cb81d905de0b74806400d800600340158128801b0054015820b00060154baf8513001a002485b80c9068a546c0fd863d05e217cc177815e8057000c00a813124d20fcc01581d7172500ae289975f0006015493485f1134e466c01591dd018a546c5fd402b800649a42f88513002a5d7c874958d134e550c11881172a3607ec178808d00fa357a001d2e900e2041c00a802b0206029408b975f010213ec0f3808f027249a44da848d07e6134c001408180e20c4400a8103043e029408b81bb136a077c13e86b3026501c6052975f012249a41f9976100e2172c45584c915fa09f418b864080e3024408180150376077c934821f014a045cbaf851318b601c413b827d0d660202048c015014a00ac081975f09f6079c047926907e604c409c86d30a265d7cbb096c526f6043401b86c10aa626c4523809f13760a1c056828303920da2047c34704063e6a015c0150a2604bc00a80b1041602ec0b5926907ba5d7c08185130cee00ac3689629232a1d2c26c88ab17d202449fe8701011e2e62015c0a5002a02c410589b5091a134cbaf926907e604c409c8103022e13ec0f38003805600dc434822d03b6032c1ee821f278a077c11081f11072000c0d48235015d02ee00a80b1041649a41f9813102725d7c08180a5022e04f40ad89b5091a134c0b19295005600dc434822d017641ac06d4163814a005405881730415056e00a8513025d04f6b148791131e05ca058d75f02060054289815902b649a48dd813d068a041ca8d81fb0c7a02c20add75f002a02940af80152dc5040ebaf801521d24ba401181031b8213ec0f3815a82070054baf810282bf13ec0f38f452042057c7cd415b848a050e1a28dfa82070e5c1a381d927ba37ca058c2f105dd029600a80a50046029408180b1027249a41f9937b156600da065c009192102c60818ad50279029697480150196029408181430d2a1afcbaf801502b643a40de91f924aa0af440b81e1135e02c20adc0a515aa050c9bd810305fa00dc2898695220a17e41ee91370012045cbaf8015251e5a241bb80db2c5213645f48de50121036e0ef82f303ce087c06d80031ede06947cd4143802a3402052c0150a260294097d51b1a010326081968123f204f406180c88197059c1a240a58a2649a4200840726f6040c1f980370cee032c8fc90e914ae00540b28d8d014a216c1cb81d91be5029600a926908020bcc20380cb23f243a4b44975f03ce08840b28d8d022e04bc88881df043e076c6f981f1019a0292097c01524d210049bd840707e6040c0658037045a190c42a8d00819719dc06181e302aa255c064c00d27b10236358808d1a71022671285751c5900ae0428089019100560158015036500ae00a86932bc218d40ad86bf25d64f9c2f985f500561d5a00ac693003a032caf086350d7e4bac00a85f517b64e52065c51321ce56343b1869324d24bac7ad83f302625b1492b91ef0d5a1afc2f8812f003a05e493483f30a26439c9758f5b0d261d8cb62925702aa47bc35f86ad0cf6032c4b085f102ca56341849689028637940b140cba5d604c45318321019607d20b1c02d2b2a05fc5688f588287007418481790286058a0bcd26907e6144c8738693010a298caca928f0176153a0b1d2eb026249a41f985131eb6439c3b18693003a0abc0f08961011221e498685a5113a56542a883970232495c5218a0d141628445078af51441050e289926907e61a4c0a1959526f6298a0a1d26907e6144cac687630d2630e43b2971f0a9504be5e78a57006d032606490b8813b045c011812f0286117c07f81df0c9219040bb864f0216027402c412f804603fc0a381bf022e1fc4097878d03be19240bb810b2d2e03020a1c509052615f42d2817710b20712097c67f20ca03b6358810a81b7079c27d8ea0817f018c021820503be1a0402c959f0ef21c6c0854081abb20162017c18501d2019a011c277017e370401781770102019c0118097021605e402c812d2b3e533c8ad40cd80b2018c0278276817f06fc13b8097021601641bf8313167a05e2040c277017e020404b40bf812e)))) (q (q (ReplayFast.packedGroup 6 0x240428f271aee010e0069089018e18d492f4009801a00040428f271e4a3c6409f8f1d1aee08ec77a80091e020b249f6800b01c2017c352808700ea01cc0b48edb018a3b0c0e8808907ae0f547908c25011a3ca43088042811b4a8c25e86ed252e5174145823d1dd1022600680851e4e3c9478c8d7700e6031c09f8f1d0c6a109a043c0091e0202147938f251e3235dc09f8f1d04763bd40258ee904be018a004c01d1aee4fb4078908b06120c340048b10810b18a40438085000f001c78040879e3a0b64792408580c6098c6bb85df1de9001e006800705f635da040c02b152501f6003800c80e318ec006406f803a02da033d6f50019016643a800c80ab00745d540538d5a0032000c00d0d5a003431d8000809300240494001801a20146fd80530002012406392010bf1014e0068001261a1ab48a88c990c810126bb385f88087135432f4001a02e37ec9f6902105b237ec09f90111d425d9c812901125123fcc0628c99204e08ac130825b00010106402800c807f0afc695402f81460f32015c0631792342c00e8c290626327c1bf802b12a2569412f8c94805700746148c9f06260dfc59e8b630c9e00ac682824b0d42190c1e28005041e1df41378c6b03462e02015c00d0d2618d418c4019803a06c400c4029a906003200ec01d0019008ead984fa8037040400d80230112368a011c2b9023d006e71682b91c2900664718b1a802b380c702813f1c1100460289314801b000c08586b100ce19fc00a8065002204b441b90d50036003400c94d308be0cb200cc01b001a016400a806500ce19fc00886b10d7a1de401181d7003208c413b81ff2a09006e13b80ff00ce006c0c286b50022387200dc01100ce19fc00d80ff002a019419886b500de09da00ac01b002a370400a827700ce061448680ff232a051c8bb876f004214240e7401b803600541b8828b00ce06642cf867f0022042c35886bd0f1a1de413b8029012e03fc5098058805309dc008803e8037019c0cc859f0022042c35880cd0085005613b801b002a087c00881f729e601c200dc277002a07dc10f801129e6012200ac02300ce076413b80d9002a06fc05e8042802b076407f827700221a0402c81710332167ca79811713f20622008c04103be00a4033810b002a00440df80ff06fa0164346831b0102172413b801b15ea00240c280c1122e09bc3be884913da0cdca7d81250986357200dc1a1005200540df801101fe0164040827703fe00ac02a86c0802b01040149195025a0dc40cc810b00ce1aec02c868d002a09d415b81e704ee0c4c542954d030a045c01180ff070e072c32496db02ee16944118271046207e498385f8802b042c02c868d00524654096837103ae018c01783ff002a03fc18d838700a608740fd827704962e8440c8c9504221df42d2864f03fe061c27886410036094a029c38706361a34145823104ee0c943b790550ef6457490886c704a2091a017c5f9277208c40fd83c504ee03fc18a832522e22e82014c2770082021401480ff0332042c0338315005e370409685a910de082c02988ef022e021c8b982310bea17e402c8387131a01f40a4845302d9021e085812d0b521dbc82a921100b1014e1ee84850bf20a4c11892e4805302140338509008206649bd837100520654029818500b218dc13b82750169021600880ff00ce021409682770082058435d802f018209bc04e89ec810b1724040c009235901f615b848a80f7117caf582a880e3004407f405584e2061403381610da605bc13e82e8808301040c280670d7609dc0ff8055001a010c07f831500fa14240be81cf0e4e1dbc05981b680ab09dc020818500ce075c04d807b01fd010613b804101020cc401180670086042c6e0812d00420214a69845f142a2d5403885f907ba36c43ef877900a902163f690cd00a9008615482090c8e321c0108a46808309dc0df80810082042a040c02301fd0106198837d0086020414c82950082463a040d55f052224da010c22d004101f613882ec80f752fcb6a80e90ede0aa48ae864704de09fc957817704f60abc139803680e30bdc096406f901a43340218055ac06018a024c00d01fd010687b922e802b09b400a832c8033004400c80c301ae064c073867900920a5c0204049802200640c980d70186039c33c80d505c5006600880190606352a00cc01900220db483f40198022006402a804900f501566a58011003219e41828883053e0ac40fc4049a57e0c7c33c836d10d202e4050888305820aac1af82ae807f087c02c81ff2bb1006600c8010804309c4a8d401986da0a0495883ad057500561528868802300541b686c10da601541a0807100aa003400480490022006437f80208033003400c800900520144aa2802183ae0f0a00cc00d00120064aa286ff06450066006800900324c541b18aa10bca524c83b965e8033075c006831f063a006401080e2803319e433b8c7b10d1004602a800d005200441e08739007d004600680090b82012402a802900e2000c1fc801900221eda024c00d005201c403e804900de00440ba82ff0309004613e80111b4101be024800d00e201540378271008207e40408281001a0024365973707390206042800d00fa19dc1af854b0bca5cb4040883309250206006972d001203144558d310582292c0ba406f80920034014807100fa) (q (ReplayFast.packedGroup 6 0x28c7d38f331db2057404380ce80c3005c001800f01d603c406e8faf1f2e3cd47418061031612cc16581dd1f56095cae885f10dda11f4a2e8f80808b00c4001801f001e006c1bc80f300b203440a2801701d603c402280f101d6020c0c580f301ba04b405580870131020e7598f1f1ffe06b41d180b0808b0f1c05185d703a60de4018801f17b233fc04180d1028a02a40488045010e3c52068c035005a007c193409199fe074c05480451dfe3bcc1d1832f012101160e9812b024e5c5c74c918b008902a67a58e5d1d82574423e8d6e813302647628e611ea202a47a1409980ba03447e68ef71d1e02647f240d183a60b5419780d11d663c7c46d82e105d5034625982c2819f0f1c0518fa71f263ccc7c2814b0be2097c7be40bb801e03ac07880f3004e3a3475a8e9b1cbe0cbc1d180b9056e0242013c00f01e6002400f807502b200ec0d681d3001e03c40798215017611f4ae880c92e2e03ec013871305ca1cd40228ffa81933d4c7a7813f1e9902ee0e983c91ade3d4c7a082b7074602e200dc017014a006a055d0411e3640fc7fe8fab1d5e02a60308099896606b40c6405780ae40dc81c818b2065015e02b9035027e40c200dc00f003e01d400d8169002e032c07980c7006a109c036c05916b5015e1e380a3205d006e070801701aa0104007801701aa000c07880c3018a02ac063865f04b6006c2f880630436033c521401b8bf20894321401780a6003c0638035003e01d40b48017084e002c06680c916b5005e00d8053001e03fc0188003002e03cc07580f1018602fc08080d70d7e5a741698197023e177c02b8e7b00da3e8431389a70cf501b663c8bd914362894b3780ba80af5a7408c80cf0a19006e029800f003e00c4001801701d6030c01a802d10d2006c05f80d70cf61afcb4e810b01d9006e062801a804337a40868dee803b0a1c321401b850e2fea007c00f0bf202a411280c517f500661a98018802b028c6fb400f801e000cae8400f8062007c00780a9018e031432f8228801f00d40638015222202a421380c3018a00c4016801f000603040338b5b0bea035c59b8223044e089484d8b931bbe1afc13882b30036051400780ef013e018c3a08d4f0231003e04f80d300ae003c2e9806302661d0200ac0c7006a02a4213801d0222005400f80310186000c0608b5b2ba2055c010814101b100861988099013e03da00ec0150152031c062801f005a00c412d8035018602ac21380f501de000c0608b5b02ae007435f80d506a6071c159827101a2048c6f9401d803a0504360401d8062030c06380350152109c060801516b6055c070816709f603bc0e190690566008200ac003019a17ac06180c50156031c01a80a9084e03d427b81552ba200540a18105020e01b413a8de905ea05c400e406d80da04bc61041358b7e2f8a091c1430266041415b8bf881530294054410d827e37aa06cc35301aa1b02054c0bf01ae1afc054910526c6426c0628175013e0b1a054d4ed017e000c33c80a901b200c43aa8625045e15049b5815a8217030c02840a9817e006c13880c300620acc05f80d70d7e00b400f828702c602a200dc67901ae1afc0e281c701de02645c181110a7a1c5c00d827081cf018c3a08013019f057c15b8104810b590c692406b805e018a02bce2d1c42028c719402f849200bc5fc400f801e039c098810b1c0d001e02c8063000601f400080070246015c088808502da0434065819d27f604d41064057810a001c03e800100ca02740b3800b019617c40ce816d07ba015c69393fb0d820cc4b6281c10a0e09c4254975108be154c2d285770fda1fc43ed879f051e01aa02bc057243205bcb69408580fa001c00086bf01aa03240318003267a17cc06782f10002048c042811f1a0a347c15b8e2a810b015c0008123079e4864aee803703061d5404f8084819f00040918e2e803b00740674011803a00420bac01d0f8103f600e80fc80db00740d7406b803a01b2006c06b001905ce5d3800c82e300740cf416f835600320b6d5e10019059600e819a82c7007410c416183e600320afc1810019056e00e817a82ab25d40064151803a2d5a0a3c01d1339050e00e8ad0823b007408e4141803a26c209ec01d17b504e600e8ca2826700744db4131803a0e72097c01d17d504b600e8a8e8253176c0064125ae120032090c4490019046600e8118823f187c006410d803a2ae2085c01d154d041e00e8b2e820b00745f64103ae0a0032080d153001903fe00e963681f3589400640ed803a4c52074d4db0019039e00e926481c75b8400640e1a3de003206dc01d23550366848800c81af1aa400640d58d4e0032066c6cd0019032e352800c81931a8c00640c18d26003205fc691001902ee00e8a708173007464f40b7803a24ea059c01d192d02c600e8a74815f00741cb40ad803a0c32055c01d0729029e00e8cb2814b18d400640a1803a301a04fc01d0611027600e833e81371aac0064097803a2d1a048c01d1805023e00e8cac811b007465c4089803a314a042ce2f1bb2098c6f6405f9f7251947de400ba1320032003c00d001218ec7938063000e098c1328ef51aee0544774400980020214793805f1e3a35dc0048b5902d23b0c76d81d127da002c9448f0100c2021c77a82c90be23ba412f821701562df2043c00d2112031431a825a80bf) (ReplayFast.packedGroup 6 0x4334072805d001e097436e880c801f000c071806480032f8c0018c4300021acc35b86b50cd61ae46858c850be60f7405a8335155e045c03c400180ce0094031800f008201f406080251886003cb5b825900360cc4000401b8006349404284fb208e3fa415b814e8003000c01285f50be6005c007819d000217cc2fa80d70d7e04f4b5b8b93111e0cb48e34001acd6000c860803327da4774000975116b5003e05f816d0206047c07486bf079e04f45c9800f2bba192403e80031a4a342c046801b29462aba012c0031886018c01b806700ca009405f89a70bea03a433d823107ba141ca9f87770fba342c017852a804b00fc5bb804f02520092020c07d007d00de033803680770234695826716ed00de04f8165200600be03e80030035008603e82b6800f00840034023800a011a010c1b5282100760338c36802b0304b3a9487029243c2004c015011d001e0b880a0800b00742fe864f000a01c4636400580c6001c00e8005002e0004118802f0bf241e40369088800b001c118801d000a028460b8b89046e2ce412780af17ea0df40204007803a001c038864f0bfa001400e80090142018c2f8864304de01bc11280230042090401ac2f5167100268ee804b018a00240508bfb04de008a003c037003a0014328865313a201c460b85f9007641e401a800127da010c30480071f75010e7738f7d1e6e3a1407d80df03a20a8a003c5fd0c12028c02f80071efe0d3c79c40419c0a18246e9403b9b7618246e1401d803a001432786430bea09bca76810f004708c45c482432abe0b7a00ec0a1000b00740028054803b00142fe837f003a01f400f806301160bc41d287990e9a09aa00ec0050c9e018c1bf8643165209bc95c8b9b21da4dbc7ab4005800a081c3ba874f003a18a4031824b046e09a200ec0230c9e0014321826f040e1dbc8ae8f570112007414595f70be9008e1bf8005062602f2002c3130ca2194c2fe864f00c6092c01d837f0d421df43bf87710f3254fc1d2823105f209541bf800503aa083c08b85a5002e056402080030046232c09b8b41144e0b9c2d480788083093c05780171a1a17d42fc8dd300e22ff40008552807717f404b8643078a09bc0b88089245e4dbc128403782b2005a000c169000100d60b5800080630354000402f81960002016c0b9003e2d8a011c01f00462db459c802984aa009e2d280e2804700041be801f069602740578b3904aa16942d482710006030403e8b630a9e0adc0b48e08803f0bd40314017813a000200ac2010165004607e8062801747749ca91092542012c004803680030004b818c0f00a5000609080290046002c00b80010082007c00a8dfc8017004407093ed0046002c1f291dd0d7e010464c80c700a60b4c01481a7095a030424986411bba4c3404a867a8017014c01481a7000617e4025800b0485008e01480530182008c02197672d960134063800916b6054c43c80411c8d008e02980110be206e2008c0e10052051c090811d0002008c02080108047051c011401fa0f6007a011c0f121164fb40a8401f898e4c34011401b9a4a0adc6854019811e0dfc61b40179bfa0f1c6fa40159bee04fc6fa40119bfa0f1c0518df5240237da007c11321b1002e00580351872002400f8073017e02940b696b70d7e027c3aa85f529da1884113800f06c2039a007c6bf015e312406d400b8022027c0078009003e01cc005806300262d7c05182d91c5d004600596b6801f1d54005c0a5001e004400a800b0be24afc04f80690012007c039806a802b007c008800f2ba200c400a8139241a08a200ac009003e01cc01a86bf019a221c06894ed01aa0062008c009003e01cc057813b020a0054004801f00e602bc09d814300225adc3aa809f00250046004801f001e01cc057813b0be20044082801528ca5c0c6e48de31bde0a340248106802b0adc02c8132802317c40578009003e01cc00880d5002e00547034017815e002400f80732ba20f7400b8e090012007c0398143020a00bc05682db013e08bc198831102322a1409a4017815e028c7028015828600bc05682db013e49d44bf4011800200546fe400f8012007c03981108013005c001800f01e203cc10a8045005a02640048fb31f5a3e5409f8fa92ba217c4043847d1efe01847c340098132003c0798003003602440228009005a00ec00f807502b2031406180eb00220d2c06e8215004e06b40289039059e3d4c37a8fef044a45a47e38f7b23ce1cfa028c02d001e03cc001801b0122011400481ad013200ec00f801700ea056406280c301d6004404180c903a203eca36812b0e220adc918402d801e03cc001801b0122011400480c5018603ac0088035003e00b4434834b002e031c7408e5f28da1c4438f91eb1cde026c213909f00ae014204dc00f01e601140758e8100360d2c00180910012030c01a801f005a21a402c8eb5018a004472f946d0e221c7c8f58e6f002e3ac409f8ead0be2021c11780bb22d23aa2022c0c50186003c075801b000602440088045013300d400b80c7014a109a008c035003e00b4434803102ae03040b4809b0d7e5a74008936302610246018801f028a015e07f80d0808b011400780f3012203fc02b4091801e006c00b80838be2021c4dd406184be084a022c031001e006c00f8017000603c410a837901a205140228061078e))) (q (ReplayFast.packedGroup 5 0x17f4347824b041e08444c58039000d005e0318017003602c400c80010c520034133801b002e293a00dc003001a006411b802b024e0cac3b790550eea1d3c2d080010c52006c17a904b18861ac43458005007a1b140138c368037000c0068019005608dc09380010c520284189824b2161006604b8b39001a000431485fd001e00ea00bc01700c6003462180010c5217f401d401780c6006400b8035000a0064084801327f606d200cc0a1002f004c006801727f6001a00bc0050626092cb7382510efa1dc4acf8096802700c4000400d801a018a007c00504960dfc007400d97c600345948001014a01545c4802317bd00360068000801f53ec64a884b0cde3522006c0a5078a2f8c09a8bdf1712022c5cd800506363252005c00301010006007800300c617d404f800b00ce006400080131a410006001806700ca005c55b85f504620004358880d219a54fc02a805b0911002e2fa809f00c6006c00e800d02e603e4057800728aa002c3a0401d800617d400b82310002006400e801f017200b4aae401f8bea006404f801300c50076001809f00c617d40098bc88037000c2fa809f00c60204033801900275a0c9ca92a1018201f400582b70026045407494548033005c03185f50462000400c808f17b20b149144017800600043588b89014230a459c8017149e049c2d0803d0039005e00185f5002e2e2411880a100022ce400f893717ea30a400681290be6594c61b82b707ba01ea00bc003171217d411880a100022ce400f893717ea30a403186b11a22307c236807f0b3e293c3bc836f064a0c4408d400f8bea08c4000800f00362e240508017187a1a2c00294e9078a2fd200dc00f0bea005c00d80630bea08c4a9f876f0ef600840538251078a001a010c31300c617d4118800106fe2544aae8d71029a57fc35084c3059a0be40e8829c8037000c00780010bea01541bf801717be022c0028c95063606545cd401780060904074811f079e01f4204400f8bea000400b8a310662003c5c4805511d628ec5c9801b017e05cc5ec909d0a3e054c878401b80aa00045c4837f00c62f7c045800526a23254425884f0cde201c3cf860b2ace0bc407c8bd8801f000c19880810bea08c400780a101620c4ca9f81270b421dbc3bd801b01d205cca7383dd011e0adcaa6401b814202dc0318001014e2e8401c8088801f000c19885f5146211f41458063156e08c4000800f149e242c5c9801b003a000c2fa82310102049c1958777100200849ed401b800617d41188081149e049c19587770e5a00042d280e3186e16a4a52851f05d1003e358825512a254fcaae8d71029a16940ea84c3059a) (q (ReplayFast.packedGroup 3 0x29c69580291879001600080a5000630f40038001014a000c0538001014a0034001800b00220014004400b801a0004052806306fe09541d285a50f321e543bf90552cea00540a4867902c2154a004c00b1552265c68f4007800202940018d2a800b004c83440038006005c0038375000a02e403185fd00fa0cc404980a10496049400484fb001e023a003c063002e001c00680050bfa0f14001824b0d1e02e4058817100ed001e0508005802e018c0028007155e004c8348016801f0adc7f34007802641a40008629001e293a002c00d00c6005c00c801b1886001400383bb17e9006e00992be8033000c0d0802b024e) (ReplayFast.packedGroup 0 0x3e800d0006000403180a5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37546 : (runProg 6 (evenMask 217) (s37546,get4 s37546 0) p37546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7723 u108 108),(R u1 Z3 1)⟩,⟨Z774,(R (R Z4880 u56 56) u120 120),Z774,Z774⟩,⟨(R u114 Z1755 114),(R Z5435 u91 91),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2619,(R (R Z6846 u4 4) u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4999 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1927,(R Z5580 u127 127),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6941 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4339 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2080 u120 120),Z5772,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3388,Z7123,Z3388,Z3388⟩⟩,⟨⟨Z620,(R (R Z4722 u56 56) u120 120),Z620,Z620⟩,⟨Z1562,(R (R Z5316 u90 90) u91 91),Z1562,Z1562⟩,⟨Z2334,(R (R Z6749 u4 4) u80 80),Z2334,Z2334⟩,⟨Z3577,(R (R Z7407 u80 80) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R (R Z7759 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z4920 u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1802 107),(R (R Z5463 u91 91) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2661 u113 113),(R Z6866 u4 4),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z292,(R (R Z4112 u56 56) u120 120),Z292,Z292⟩,⟨(R Z1098 u30 30),Z5037,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨Z3102,(R Z6996 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z452,Z4414,Z452,Z452⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2126 121),(R Z5846 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z7158,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4749,Z652,Z652⟩,⟨Z1606,(R Z5340 u90 90),Z1606,Z1606⟩,⟨(R u62 Z2367 62),(R Z6772 u4 4),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3620,(R Z7456 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7808 u108 108),(R u1 Z43 1)⟩,⟨(R u114 Z909 114),(R Z4952 u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1844 u4 4),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6888,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4195 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R Z5072 u84 84) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7046,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z489 u90 90),Z4469,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5232 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2230 107),(R Z6409 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,Z7243,Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R (R Z4796 u56 56) u90 90) u120 120),Z695,Z695⟩,⟨(R Z1658 u80 80),(R (R Z5372 u90 90) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2434 107),(R Z6797 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3668,(R Z7526 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3988 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z4974,Z974,Z974⟩,⟨Z1893,Z5535,Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R Z6913 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4285 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5108 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,(R (R Z5729 u56 56) u120 120),Z2048,Z2048⟩,⟨Z3326,Z7083,Z3326,Z3326⟩⟩,⟨⟨Z559,Z4582,Z559,Z559⟩,⟨(R Z1495 u125 125),Z5272,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2258,(R Z6731 u4 4),Z2258,Z2258⟩,⟨Z3533,(R Z7316 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z725 7),Z4828,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1723,Z1723⟩,⟨Z2488,(R (R Z6819 u4 4) u28 28),Z2488,Z2488⟩,⟨Z3725,Z7600,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R Z7734 u28 28),(R u1 Z10 1)⟩,⟨Z779,(R (R Z4901 u56 56) u120 120),Z779,Z779⟩,⟨Z1760,(R Z5441 u91 91),Z1760,Z1760⟩,⟨Z2632,(R (R Z6852 u4 4) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4062 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z5009 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1933,Z5588,Z1933,Z1933⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5150 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R (R Z7133 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z628,(R (R (R Z4727 u56 56) u120 120) u127 127),Z628,Z628⟩,⟨Z1571,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1571,Z1571⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6754 u4 4) u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3593,(R (R Z7419 u80 80) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R (R Z7764 u28 28) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4936 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨Z2666,(R Z6872 u4 4),Z2666,Z2666⟩⟩,⟨⟨Z296,(R Z4135 u84 84),Z296,Z296⟩,⟨Z1104,(R (R Z5048 u56 56) u120 120),Z1104,Z1104⟩,⟨(R (R Z1974 u110 110) u118 118),Z5630,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7004,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z460,Z4427,Z460,Z460⟩,⟨(R Z1312 u28 28),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2151,(R (R Z5866 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3452,Z7166,Z3452,Z3452⟩⟩,⟨⟨Z657,(R Z4757 u84 84),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R (R Z6779 u4 4) u80 80),Z2404,Z2404⟩,⟨Z3637,(R Z7463 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7848,(R u65 Z63 65)⟩,⟨Z922,(R Z4956 u91 91),Z922,Z922⟩,⟨Z1850,Z5510,Z1850,Z1850⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6892,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z5684 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3234 u64 64),Z7059,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4502 u56 56) u120 120),Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),Z5245,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2235 107),(R Z6713 u4 4),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3505,(R Z7255 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u110 110),(R Z4800 u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R (R Z6802 u4 4) u108 108),Z2454,Z2454⟩,⟨Z3677,(R Z7568 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u4 4) u28 28),Z4979,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1899,Z5544,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z6924,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5117 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z5736,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3339,Z7090,Z3339,Z3339⟩⟩,⟨⟨Z580,(R (R Z4639 u56 56) u120 120),Z580,Z580⟩,⟨(R Z1499 u125 125),Z5285,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2262,(R Z6735 u4 4),Z2262,Z2262⟩,⟨Z3548,(R Z7339 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u50 50),(R Z5419 u91 91),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6831 u4 4),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3733,Z7625,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R Z7743 u28 28),(R u1 Z15 1)⟩,⟨Z783,(R Z4908 u84 84),Z783,Z783⟩,⟨Z1788,(R Z5447 u91 91),Z1788,Z1788⟩,⟨Z2645,(R Z6858 u4 4),Z2645,Z2645⟩⟩,⟨⟨Z269,Z4071,Z269,Z269⟩,⟨Z1080,Z5014,Z1080,Z1080⟩,⟨Z1940,(R Z5597 u127 127),Z1940,Z1940⟩,⟨(R u121 Z3046 121),(R Z6972 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4367 u91 91) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5165 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3424,(R Z7141 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z635,Z4734,Z635,Z635⟩,⟨Z1581,(R Z5328 u90 90),Z1581,Z1581⟩,⟨(R u62 Z2351 62),(R (R Z6760 u4 4) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3610,(R Z7436 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,Z7771,(R u65 Z31 65)⟩,⟨Z864,(R Z4940 u90 90),Z864,Z864⟩,⟨Z1823,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1823,Z1823⟩,⟨Z2686,(R Z6877 u4 4),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z309 7),(R Z4163 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5056 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1981 7),(R Z5637 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7017,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z470,Z4439,Z470,Z470⟩,⟨Z1360,(R Z5209 u91 91),Z1360,Z1360⟩,⟨Z2162,Z6029,Z2162,Z2162⟩,⟨Z3469,(R Z7184 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z667,Z4774,Z667,Z667⟩,⟨Z1639,(R Z5353 u90 90),Z1639,Z1639⟩,⟨(R Z2423 u43 43),(R (R Z6785 u4 4) u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,(R (R Z7475 u80 80) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R Z4964 u91 91),Z942,Z942⟩,⟨Z1857,Z5516,Z1857,Z1857⟩,⟨Z2842,Z6896,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4254 u90 90) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5699 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R Z7068 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4510 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5255 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6717 u4 4),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3517,(R Z7274 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R (R Z6808 u4 4) u28 28),Z2461,Z2461⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z189,Z4017,Z189,Z189⟩,⟨Z1024,Z4984,Z1024,Z1024⟩,⟨(R u117 Z1905 117),Z5559,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2947 57),(R Z6928 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4311 u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R Z5127 u84 84),Z1184,Z1184⟩,⟨Z2061,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2061,Z2061⟩,⟨Z3375,Z7099,Z3375,Z3375⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4663 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1541 126),(R Z5297 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z6740 u4 4),Z2295,Z2295⟩,⟨Z3564,(R (R Z7358 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z759,Z4854,Z759,Z759⟩,⟨(R u114 Z1744 114),(R Z5424 u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2602 114),(R Z6837 u4 4),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3741,(R Z7688 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R (R Z7750 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4913 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1793 107),(R Z5454 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2649,(R Z6862 u4 4),Z2649,Z2649⟩⟩,⟨⟨Z288,Z4089,Z288,Z288⟩,⟨Z1089,Z5029,Z1089,Z1089⟩,⟨Z1948,(R Z5607 u127 127),Z1948,Z1948⟩,⟨(R Z3092 u64 64),Z6985,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z441,Z4391,Z441,Z441⟩,⟨(R u57 Z1245 57),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z7147,Z3430,Z3430⟩⟩,⟨⟨Z647,Z4741,Z647,Z647⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5333 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2360 62),(R Z6768 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3616,(R (R Z7444 u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7787 u108 108),Z35⟩,⟨Z878,(R Z4945 u90 90),Z878,Z878⟩,⟨Z1830,(R Z5492 u91 91),Z1830,Z1830⟩,⟨Z2700,Z6884,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,(R Z5066 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3182 62),Z7037,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z481,(R (R Z4459 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1365 u28 28),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6095,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3473,Z7210,Z3473,Z3473⟩⟩,⟨⟨(R Z678 u30 30),(R Z4785 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1653 u80 80),(R Z5363 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2428 107),(R (R Z6791 u4 4) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3656,Z7496,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4968,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1868 u108 108),(R (R Z5529 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2850 u56 56),Z6900,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4266 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5710,Z2030,Z2030⟩,⟨Z3321,(R Z7075 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z546,Z4570,Z546,Z546⟩,⟨Z1484,(R (R Z5265 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2254,(R Z6723 u4 4),Z2254,Z2254⟩,⟨Z3524,(R Z7298 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z4816,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),(R Z6813 u4 4),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3708,(R (R Z7593 u28 28) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4038 u56 56) u120 120),Z194,Z194⟩,⟨Z1051,(R Z4990 u127 127),Z1051,Z1051⟩,⟨(R u117 Z1914 117),(R (R Z5569 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2963 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4322 u91 91),Z387,Z387⟩,⟨Z1199,(R Z5136 u84 84),Z1199,Z1199⟩,⟨Z2074,Z5766,Z2074,Z2074⟩,⟨Z3382,Z7107,Z3382,Z3382⟩⟩,⟨⟨Z602,(R (R Z4698 u56 56) u120 120),Z602,Z602⟩,⟨Z1553,(R Z5312 u127 127),Z1553,Z1553⟩,⟨Z2318,(R (R Z6744 u4 4) u108 108),Z2318,Z2318⟩,⟨Z3570,(R Z7384 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z770,(R (R Z4865 u56 56) u120 120),Z770,Z770⟩,⟨Z1751,(R (R Z5430 u91 91) u127 127),Z1751,Z1751⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z6842 u4 4) u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3756,(R Z7695 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7728 u108 108),(R u1 Z5 1)⟩,⟨Z775,(R (R Z4886 u56 56) u120 120),Z775,Z775⟩,⟨Z1756,(R Z5436 u91 91),Z1756,Z1756⟩,⟨Z2620,(R Z6848 u4 4),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5001 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R (R Z5584 u56 56) u120 120),Z1928,Z1928⟩,⟨Z3018,(R (R Z6942 u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4343 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R Z5146 u84 84),Z1210,Z1210⟩,⟨(R Z2081 u120 120),(R Z5773 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3390,(R Z7124 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z621,(R (R Z4723 u56 56) u120 120),Z621,Z621⟩,⟨Z1564,(R (R Z5317 u90 90) u91 91),Z1564,Z1564⟩,⟨Z2336,(R Z6750 u4 4),Z2336,Z2336⟩,⟨Z3579,(R (R Z7413 u28 28) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7760 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R Z5465 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2662 u113 113),(R Z6867 u4 4),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z293,Z4114,Z293,Z293⟩,⟨(R Z1101 u30 30),(R (R Z5039 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,(R Z5616 u127 127),Z1963,Z1963⟩,⟨Z3104,(R (R Z6997 u28 28) u108 108),Z3104,Z3104⟩⟩,⟨⟨Z453,(R Z4418 u127 127),Z453,Z453⟩,⟨Z1296,(R (R Z5192 u84 84) u127 127),Z1296,Z1296⟩,⟨(R u121 Z2128 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z7159 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4750 u127 127),Z653,Z653⟩,⟨Z1614,(R Z5341 u90 90),Z1614,Z1614⟩,⟨(R u62 Z2368 62),(R Z6774 u4 4),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3632,(R (R Z7457 u80 80) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7825,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4953 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1845,Z1845⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6889,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4199,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z5665,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z7048,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),Z4473,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5233,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2232 107),(R Z6411 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3500,(R Z7244 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4797 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1659,(R Z5374 u90 90),Z1659,Z1659⟩,⟨(R u107 Z2438 107),(R Z6799 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3670,(R (R Z7527 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R (R Z4976 u56 56) u120 120),Z977,Z977⟩,⟨(R Z1894 u53 53),(R (R Z5539 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2938 57),Z6920,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4287 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z5730,Z2052,Z2052⟩,⟨Z3328,Z7084,Z3328,Z3328⟩⟩,⟨⟨(R Z569 u28 28),(R Z4586 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1496 u125 125),(R (R Z5274 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,(R Z6732 u4 4),Z2259,Z2259⟩,⟨Z3545,(R Z7322 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4835 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1734,Z1734⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6825 u4 4) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3726,Z7613,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7736 u28 28),(R u1 Z12 1)⟩,⟨Z780,(R (R Z4905 u84 84) u90 90),Z780,Z780⟩,⟨Z1765,(R (R Z5442 u91 91) u127 127),Z1765,Z1765⟩,⟨Z2635,(R Z6854 u4 4),Z2635,Z2635⟩⟩,⟨⟨Z247,(R Z4063 u91 91),Z247,Z247⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z1934,Z5591,Z1934,Z1934⟩,⟨(R u57 Z3029 57),Z6965,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5152 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,(R Z7135 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z629,(R (R (R Z4728 u56 56) u120 120) u127 127),Z629,Z629⟩,⟨Z1572,(R (R Z5325 u90 90) u91 91),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6756 u4 4),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3595,(R (R Z7424 u28 28) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7765 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4937 u90 90) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5471 u91 91),Z1819,Z1819⟩,⟨Z2674,(R (R Z6874 u4 4) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z298,(R Z4142 u84 84),Z298,Z298⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5631 u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7005 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z461,Z4429,Z461,Z461⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2157,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2157,Z2157⟩,⟨Z3454,(R Z7167 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z659,(R Z4761 u84 84),Z659,Z659⟩,⟨Z1633,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1633,Z1633⟩,⟨Z2409,(R (R Z6780 u4 4) u80 80),Z2409,Z2409⟩,⟨Z3641,(R (R Z7464 u80 80) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z4958 u91 91),Z926,Z926⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4241 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5686 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3235 u64 64),Z7060,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4503 u56 56) u120 120),Z514,Z514⟩,⟨Z1447,(R Z5246 u127 127),Z1447,Z1447⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6714 u4 4),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3506,Z7265,Z3506,Z3506⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4802 u91 91),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1675 1),(R Z5380 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2455,(R Z6804 u4 4),Z2455,Z2455⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,⟨(R (R Z995 u4 4) u28 28),Z4980,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u117 Z1900 117),(R (R Z5548 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2943 57),Z6925,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5120 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u56 56),(R Z5737 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3341,(R Z7091 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z586,(R (R Z4640 u56 56) u120 120),Z586,Z586⟩,⟨(R u126 Z1530 126),(R (R Z5289 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2264 u43 43),(R Z6737 u4 4),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3550,(R Z7349 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z4842,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5420 u91 91),Z1740,Z1740⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6832 u4 4),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3735,Z7626,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R (R Z7744 u28 28) u108 108),(R u1 Z16 1)⟩,⟨Z784,(R Z4909 u84 84),Z784,Z784⟩,⟨(R Z1789 u43 43),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2646,(R (R Z6859 u4 4) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z270,Z4081,Z270,Z270⟩,⟨Z1082,(R (R Z5018 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6973,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5167 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5822 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,Z7142,Z3425,Z3425⟩⟩,⟨⟨Z641,(R Z4736 u91 91),Z641,Z641⟩,⟨Z1582,(R Z5329 u90 90),Z1582,Z1582⟩,⟨(R u62 Z2354 62),(R Z6762 u4 4),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3613,(R Z7437 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7772 u108 108),(R u65 Z32 65)⟩,⟨Z866,(R Z4941 u90 90),Z866,Z866⟩,⟨Z1824,(R Z5486 u91 91),Z1824,Z1824⟩,⟨(R (R Z2689 u50 50) u56 56),(R (R Z6878 u4 4) u108 108),(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1113,(R (R Z5057 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1984 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7018 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z473,Z4441,Z473,Z473⟩,⟨(R Z1362 u28 28),(R Z5210 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2171,Z6031,Z2171,Z2171⟩,⟨Z3470,(R Z7195 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z675 u30 30),Z4776,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1641,(R Z5356 u90 90),Z1641,Z1641⟩,⟨Z2425,(R (R Z6786 u4 4) u80 80),Z2425,Z2425⟩,⟨Z3647,(R (R Z7479 u80 80) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z4965 u91 91) u127 127),Z943,Z943⟩,⟨Z1860,(R (R Z5518 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2843,(R Z6897 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4255 u90 90) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5094 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4542 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1471 u30 30),Z5256,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6718 u4 4),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3519,(R Z7283 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4812 u91 91) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5395 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z6809 u4 4),Z2463,Z2463⟩,⟨Z3694,(R Z7590 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4021,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1044,Z4986,Z1044,Z1044⟩,⟨Z1908,(R (R Z5563 u56 56) u120 120),Z1908,Z1908⟩,⟨(R u57 Z2948 57),Z6929,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4314 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1187,(R Z5131 u84 84),Z1187,Z1187⟩,⟨Z2067,(R Z5752 u127 127),Z2067,Z2067⟩,⟨Z3376,Z7100,Z3376,Z3376⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4666,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u126 Z1542 126),(R (R Z5304 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2308,(R Z6741 u4 4),Z2308,Z2308⟩,⟨Z3566,(R Z7360 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z761,(R Z4858 u127 127),Z761,Z761⟩,⟨(R u114 Z1746 114),(R Z5426 u91 91),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z6839 u4 4) u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3750,(R Z7692 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7752 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z4914 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u107 Z1796 107),(R Z5456 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2656,(R Z6863 u4 4),Z2656,Z2656⟩⟩,⟨⟨Z289,Z4091,Z289,Z289⟩,⟨Z1092,(R (R Z5033 u56 56) u120 120),Z1092,Z1092⟩,⟨Z1950,Z5609,Z1950,Z1950⟩,⟨(R (R Z3093 u28 28) u64 64),Z6987,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,Z4402,Z446,Z446⟩,⟨(R u57 Z1248 57),(R (R Z5177 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3439,(R Z7148 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z649,Z4744,Z649,Z649⟩,⟨(R Z1603 u127 127),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2362 62),(R (R Z6769 u4 4) u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3617,(R (R Z7448 u28 28) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7788,(R u1 Z40 1)⟩,⟨Z885,(R (R (R Z4949 u56 56) u90 90) u120 120),Z885,Z885⟩,⟨Z1832,(R (R Z5493 u91 91) u127 127),Z1832,Z1832⟩,⟨(R u114 Z2706 114),Z6885,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4182 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R Z5068 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5652 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R Z7038 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z484,(R (R Z4460 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1366 u28 28),(R (R Z5221 u91 91) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z6311 u28 28) u80 80),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z4786 u90 90),Z683,Z683⟩,⟨(R Z1655 u80 80),(R Z5366 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2429,(R Z6793 u4 4),Z2429,Z2429⟩,⟨Z3661,(R Z7497 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨(R (R Z968 u84 84) u91 91),Z4969,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1869 u108 108),(R Z5531 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2863 117),Z6906,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4274 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5102 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,(R (R Z5714 u56 56) u120 120),Z2031,Z2031⟩,⟨Z3322,(R Z7077 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z547,(R (R Z4577 u56 56) u120 120),Z547,Z547⟩,⟨Z1485,(R Z5267 u127 127),Z1485,Z1485⟩,⟨Z2255,(R Z6724 u4 4),Z2255,Z2255⟩,⟨Z3525,(R Z7299 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4823 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u113 113),(R Z5401 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2477 u64 64),(R (R Z6814 u4 4) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z4991,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z5570,Z1919,Z1919⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6937 u80 80),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5137 u84 84) u127 127),Z1203,Z1203⟩,⟨(R Z2077 u120 120),(R Z5767 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3384,Z7109,Z3384,Z3384⟩⟩,⟨⟨Z605,(R (R Z4699 u56 56) u120 120),Z605,Z605⟩,⟨Z1554,(R (R Z5313 u90 90) u91 91),Z1554,Z1554⟩,⟨Z2319,(R Z6745 u4 4),Z2319,Z2319⟩,⟨Z3572,(R Z7388 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z771,Z4866,Z771,Z771⟩,⟨(R u114 Z1752 114),(R Z5431 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z6843 u4 4) u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3757,Z7707,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7729 u108 108),(R u1 Z7 1)⟩,⟨Z777,Z4887,Z777,Z777⟩,⟨(R u114 Z1757 114),(R Z5438 u91 91),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2623,(R Z6849 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),Z5002,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1930,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1930,Z1930⟩,⟨(R u57 Z3019 57),Z6952,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4350 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R Z5147 u84 84) u127 127),Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R (R Z5780 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z625,(R (R Z4724 u56 56) u120 120),Z625,Z625⟩,⟨Z1565,(R (R Z5319 u90 90) u91 91),Z1565,Z1565⟩,⟨Z2339,(R Z6751 u4 4),Z2339,Z2339⟩,⟨Z3589,(R Z7416 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7761 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4930,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z5466 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2663 u113 113),(R Z6869 u4 4),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z294,(R Z4118 u127 127),Z294,Z294⟩,⟨(R Z1102 u30 30),Z5040,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5625,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3106,(R Z6999 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z456,(R Z4419 u127 127),Z456,Z456⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5193 u90 90) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2136,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨Z3449,(R Z7163 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4753 u84 84) u91 91),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z6775 u4 4) u108 108),Z2401,Z2401⟩,⟨Z3633,(R Z7458 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7826,(R u1 Z45 1)⟩,⟨Z917,(R Z4954 u91 91),Z917,Z917⟩,⟨Z1847,(R (R Z5508 u91 91) u127 127),Z1847,Z1847⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5077 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R Z5669 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3232 u64 64),(R Z7049 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4485,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5234 u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2233 107),(R (R Z6555 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,(R Z7252 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4798 u90 90) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5375 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),(R Z6800 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3672,(R Z7529 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,Z4977,Z983,Z983⟩,⟨(R Z1897 u53 53),(R Z5541 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5113 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5731 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨Z574,(R Z4587 u127 127),Z574,Z574⟩,⟨(R Z1497 u125 125),Z5275,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2260,(R (R Z6733 u4 4) u80 80),Z2260,Z2260⟩,⟨Z3546,(R Z7328 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4836,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u50 50),(R (R Z5417 u90 90) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R Z6829 u4 4) u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3727,(R Z7614 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3810,(R (R Z7737 u28 28) u108 108),(R u1 Z13 1)⟩,⟨Z781,(R (R Z4906 u84 84) u91 91),Z781,Z781⟩,⟨Z1771,(R Z5444 u91 91),Z1771,Z1771⟩,⟨Z2638,(R Z6856 u4 4),Z2638,Z2638⟩⟩,⟨⟨Z267,Z4065,Z267,Z267⟩,⟨Z1077,(R Z5011 u127 127),Z1077,Z1077⟩,⟨Z1936,(R (R Z5595 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u57 Z3031 57),Z6966,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R Z5788 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3420,Z7137,Z3420,Z3420⟩⟩,⟨⟨Z631,(R Z4730 u127 127),Z631,Z631⟩,⟨Z1574,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1574,Z1574⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6757 u4 4),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3596,(R (R Z7430 u80 80) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7766 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4938 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R (R Z5472 u91 91) u127 127),Z1820,Z1820⟩,⟨Z2675,(R Z6875 u4 4),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5054 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5635 u56 56) u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7011,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z462,Z4430,Z462,Z462⟩,⟨Z1353,(R (R Z5207 u90 90) u127 127),Z1353,Z1353⟩,⟨Z2159,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2159,Z2159⟩,⟨Z3456,(R Z7168 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z663,(R (R (R Z4765 u56 56) u84 84) u120 120),Z663,Z663⟩,⟨Z1634,(R Z5350 u90 90),Z1634,Z1634⟩,⟨Z2411,(R (R Z6782 u4 4) u80 80),Z2411,Z2411⟩,⟨Z3642,(R Z7469 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z4959 u91 91),Z938,Z938⟩,⟨Z1854,Z5513,Z1854,Z1854⟩,⟨(R (R (R Z2795 u50 50) u53 53) u56 56),Z6894,(R (R (R Z2795 u50 50) u53 53) u56 56),(R (R (R Z2795 u50 50) u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4243 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5690 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),Z7061,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4504 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z5248,Z1461,Z1461⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6715 u4 4),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3510,Z7267,Z3510,Z3510⟩⟩,⟨⟨Z705,(R Z4805 u91 91),Z705,Z705⟩,⟨(R u1 Z1678 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2458,(R Z6805 u4 4),Z2458,Z2458⟩,⟨Z3690,(R Z7584 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,⟨(R (R Z996 u4 4) u28 28),Z4981,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1902,Z5549,Z1902,Z1902⟩,⟨(R u57 Z2944 57),Z6926,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4306 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R (R Z5744 u56 56) u120 120),Z2057,Z2057⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4647 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u126 Z1535 126),(R (R Z5295 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2265 u43 43),(R (R Z6738 u4 4) u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3551,(R Z7353 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4846 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1741 114),(R Z5421 u91 91),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u57 Z2521 57),(R Z6834 u4 4),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,(R Z7650 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7746 u28 28),(R u1 Z17 1)⟩,⟨Z811,(R Z4910 u84 84),Z811,Z811⟩,⟨(R Z1790 u43 43),(R Z5452 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2647,(R Z6860 u4 4),Z2647,Z2647⟩⟩,⟨⟨Z271,Z4082,Z271,Z271⟩,⟨Z1083,Z5019,Z1083,Z1083⟩,⟨Z1945,Z5600,Z1945,Z1945⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6976,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨Z644,Z4737,Z644,Z644⟩,⟨(R Z1600 u91 91),(R Z5330 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2356 62),(R (R Z6764 u4 4) u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3614,(R Z7439 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,Z7777,(R u65 Z33 65)⟩,⟨Z869,(R Z4942 u90 90),Z869,Z869⟩,⟨Z1826,(R (R Z5487 u91 91) u127 127),Z1826,Z1826⟩,⟨(R u114 Z2694 114),(R (R Z6879 u4 4) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1114,(R Z5061 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5646 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7027 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z477,Z4443,Z477,Z477⟩,⟨(R Z1363 u28 28),(R Z5214 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6051,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3471,(R (R Z7198 u80 80) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z676 u30 30),Z4777,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1643,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨(R Z2426 u43 43),(R (R Z6788 u4 4) u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3649,(R (R Z7484 u80 80) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4966,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1863,Z5519,Z1863,Z1863⟩,⟨(R (R Z2848 u53 53) u56 56),Z6898,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4258 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7073 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4543 u56 56) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1472 u30 30),Z5258,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6720 u4 4),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3521,(R Z7288 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z4813,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R Z6810 u4 4),Z2467,Z2467⟩,⟨Z3696,(R Z7591 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4022,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1046 u53 53),(R (R Z4988 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),Z5564,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2956 121),Z6931,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1193,(R Z5133 u84 84),Z1193,Z1193⟩,⟨Z2069,Z5761,Z2069,Z2069⟩,⟨Z3378,Z7102,Z3378,Z3378⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4670 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5310 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z6742 u4 4),Z2310,Z2310⟩,⟨Z3568,(R Z7366 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z764,Z4860,Z764,Z764⟩,⟨Z1749,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1749,Z1749⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z6840 u4 4) u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3752,(R (R Z7693 u28 28) u108 108),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R Z5457 u91 91),Z1797,Z1797⟩,⟨Z2658,(R Z6864 u4 4),Z2658,Z2658⟩⟩,⟨⟨Z290,Z4093,Z290,Z290⟩,⟨Z1095,Z5034,Z1095,Z1095⟩,⟨Z1951,Z5610,Z1951,Z1951⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6988 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z447,(R (R Z4409 u56 56) u120 120),Z447,Z447⟩,⟨(R u121 Z1279 121),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5837 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3441,Z7153,Z3441,Z3441⟩⟩,⟨⟨Z650,Z4746,Z650,Z650⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5338 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6770 u4 4),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3618,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7791 u108 108),(R u1 Z41 1)⟩,⟨(R Z887 u50 50),(R Z4950 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1835,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6886 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4186 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z5655,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7039,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4462,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1439,Z5222,Z1439,Z1439⟩,⟨(R u107 Z2226 107),(R Z6313 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩,⟨⟨Z684,(R Z4789 u90 90),Z684,Z684⟩,⟨(R Z1656 u80 80),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2431,(R Z6795 u4 4),Z2431,Z2431⟩,⟨Z3663,Z7517,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),Z4971,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1870 u108 108),Z5532,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2864 117),Z6910,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z334,(R Z4276 u90 90),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5105 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z5715,Z2035,Z2035⟩,⟨Z3323,(R (R Z7078 u80 80) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z550,(R (R Z4578 u56 56) u120 120),Z550,Z550⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨Z2256,(R (R Z6727 u4 4) u108 108),Z2256,Z2256⟩,⟨Z3530,(R Z7300 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R Z4825 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5402 u90 90) u127 127),Z1712,Z1712⟩,⟨(R Z2478 u64 64),(R Z6816 u4 4),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3713,(R Z7595 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z4994,Z1054,Z1054⟩,⟨Z1924,(R Z5571 u127 127),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6938 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4331 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R Z5138 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2078,Z5769,Z2078,Z2078⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨Z1557,(R (R Z5314 u90 90) u91 91),Z1557,Z1557⟩,⟨Z2320,(R Z6746 u4 4),Z2320,Z2320⟩,⟨Z3574,(R Z7404 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z772,Z4876,Z772,Z772⟩,⟨Z1753,(R Z5432 u91 91),Z1753,Z1753⟩,⟨Z2613,(R (R (R Z6844 u4 4) u28 28) u108 108),Z2613,Z2613⟩,⟨Z3759,(R Z7708 u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R Z7733 u28 28),(R u1 Z9 1)⟩,⟨Z778,(R Z4888 u127 127),Z778,Z778⟩,⟨(R u114 Z1758 114),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2626,(R Z6851 u4 4),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4061 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),Z5005,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z5586 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6955 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5149 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,(R Z5782 u127 127),Z2083,Z2083⟩,⟨Z3413,(R Z7130 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z626,(R (R (R Z4726 u56 56) u120 120) u127 127),Z626,Z626⟩,⟨Z1566,(R (R Z5320 u90 90) u91 91),Z1566,Z1566⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6753 u4 4),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3591,(R Z7418 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7762 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z4934 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5468 u91 91),Z1814,Z1814⟩,⟨(R Z2665 u113 113),(R (R Z6870 u4 4) u108 108),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z295,(R Z4119 u127 127),Z295,Z295⟩,⟨Z1103,(R Z5041 u127 127),Z1103,Z1103⟩,⟨(R Z1972 u110 110),(R (R Z5629 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3115,Z7003,Z3115,Z3115⟩⟩,⟨⟨Z459,Z4421,Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5194 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2149,(R Z5852 u127 127),Z2149,Z2149⟩,⟨Z3451,Z7165,Z3451,Z3451⟩⟩,⟨⟨Z656,(R Z4755 u84 84),Z656,Z656⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5344 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z6777 u4 4),Z2403,Z2403⟩,⟨Z3635,(R Z7461 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7844 u108 108),(R u65 Z62 65)⟩,⟨Z919,(R Z4955 u91 91),Z919,Z919⟩,⟨Z1848,Z5509,Z1848,Z1848⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5671 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),(R Z7058 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4501 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5244 u56 56) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u107 Z2234 107),(R Z6675 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3503,(R (R Z7253 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4799 u91 91),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5377 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u127 127),(R Z6801 u4 4),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3675,(R Z7557 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),(R Z4978 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1898,Z5543,Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R (R Z5735 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨Z575,Z4621,Z575,Z575⟩,⟨(R Z1498 u125 125),(R Z5276 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,(R Z6734 u4 4),Z2261,Z2261⟩,⟨Z3547,(R Z7333 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R Z4837 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u50 50),(R Z5418 u91 91),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6830 u4 4),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3732,(R Z7623 u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3811,(R Z7739 u28 28),(R u1 Z14 1)⟩,⟨Z782,(R Z4907 u84 84),Z782,Z782⟩,⟨(R Z1787 u43 43),(R Z5446 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2644,(R Z6857 u4 4),Z2644,Z2644⟩⟩,⟨⟨Z268,Z4067,Z268,Z268⟩,⟨Z1079,Z5013,Z1079,Z1079⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R Z6967 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4366 u91 91) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5156 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z4733 u84 84),Z632,Z632⟩,⟨Z1579,(R Z5327 u90 90),Z1579,Z1579⟩,⟨(R Z2347 u125 125),(R Z6759 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3609,(R (R Z7434 u28 28) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,Z7769,(R u65 Z30 65)⟩,⟨(R Z859 u113 113),(R Z4939 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1821,(R Z5481 u91 91),Z1821,Z1821⟩,⟨Z2676,(R Z6876 u4 4),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z306 7),(R Z4159 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7012 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z467,Z4431,Z467,Z467⟩,⟨Z1358,(R Z5208 u91 91),Z1358,Z1358⟩,⟨Z2161,(R (R Z5991 u4 4) u28 28),Z2161,Z2161⟩,⟨Z3458,Z7172,Z3458,Z3458⟩⟩,⟨⟨Z665,(R (R Z4767 u84 84) u127 127),Z665,Z665⟩,⟨Z1637,(R (R Z5351 u90 90) u127 127),Z1637,Z1637⟩,⟨Z2415,(R (R (R Z6783 u4 4) u28 28) u80 80),Z2415,Z2415⟩,⟨Z3644,(R (R Z7470 u80 80) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z4963 u56 56) u91 91) u120 120),Z940,Z940⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨Z2825,Z6895,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4251 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5692 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),(R Z7064 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4506,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1469 u30 30),Z5251,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6716 u4 4) u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3512,Z7273,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R Z4806 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5390 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z6807 u4 4),Z2459,Z2459⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4012,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5550 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2946 57),Z6927,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4310 u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R (R Z5126 u84 84) u127 127),Z1182,Z1182⟩,⟨Z2058,(R (R Z5750 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4662 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u126 Z1536 126),Z5296,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2267 u43 43),(R Z6739 u4 4),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3563,(R Z7357 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z754 u80 80),Z4852,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,(R Z5423 u91 91),Z1743,Z1743⟩,⟨(R u57 Z2522 57),(R (R Z6835 u4 4) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,(R Z7678 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7749 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R (R Z5453 u91 91) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2648,(R Z6861 u4 4),Z2648,Z2648⟩⟩,⟨⟨Z287,Z4084,Z287,Z287⟩,⟨Z1088,(R Z5020 u127 127),Z1088,Z1088⟩,⟨Z1946,(R (R Z5605 u56 56) u120 120),Z1946,Z1946⟩,⟨Z3071,(R Z6978 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5171 u84 84) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z5831 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩,⟨⟨Z646,Z4740,Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5332 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2358 62),(R Z6765 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3615,(R (R Z7440 u80 80) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7778 u108 108),(R u65 Z34 65)⟩,⟨Z875,(R Z4944 u90 90),Z875,Z875⟩,⟨Z1829,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1829,Z1829⟩,⟨(R u114 Z2695 114),(R Z6881 u4 4),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z5063 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R Z7032 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z479,(R (R Z4458 u56 56) u120 120),Z479,Z479⟩,⟨(R Z1364 u28 28),(R Z5215 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6081,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3472,Z7208,Z3472,Z3472⟩⟩,⟨⟨(R Z677 u30 30),Z4782,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R Z5361 u90 90),Z1650,Z1650⟩,⟨(R Z2427 u43 43),(R (R (R Z6789 u4 4) u80 80) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3963 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4967,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5520 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6899,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5707 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7074 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z540 u91 91),Z4562,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨Z2253,(R (R Z6721 u4 4) u28 28),Z2253,Z2253⟩,⟨Z3522,(R (R Z7297 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4815,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5398 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z6811 u4 4),Z2472,Z2472⟩,⟨Z3707,(R Z7592 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4030,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1049 u53 53),Z4989,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5565 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2957 121),(R Z6935 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4319 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1196,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1196,Z1196⟩,⟨Z2071,(R (R Z5765 u56 56) u120 120),Z2071,Z2071⟩,⟨Z3380,(R Z7103 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4671 u127 127),Z599,Z599⟩,⟨(R Z1547 u90 90),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2316,(R Z6743 u4 4),Z2316,Z2316⟩,⟨Z3569,(R Z7379 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z768,Z4861,Z768,Z768⟩,⟨(R u114 Z1750 114),(R Z5429 u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z6841 u4 4) u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3754,(R Z7694 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7757 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4919 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1799 107),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u113 113),(R (R Z6865 u4 4) u108 108),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z291,(R (R Z4111 u56 56) u120 120),Z291,Z291⟩,⟨(R Z1097 u30 30),(R Z5035 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,(R (R Z5614 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6992 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4411 u56 56) u120 120),Z450,Z450⟩,⟨(R u121 Z1280 121),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5844 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3443,(R Z7154 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z651,(R (R Z4748 u56 56) u120 120),Z651,Z651⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5339 u90 90) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2365 62),(R Z6771 u4 4),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3619,(R (R Z7451 u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7799 u108 108),(R u1 Z42 1)⟩,⟨(R u114 Z897 114),(R (R Z4951 u90 90) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1839,(R (R Z5502 u91 91) u127 127),Z1839,Z1839⟩,⟨(R u117 Z2761 117),Z6887,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4187 u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z5071 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z5656,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z7043 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z488,(R Z4467 u127 127),Z488,Z488⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5224,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2228 107),(R Z6315 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3491,Z7241,Z3491,Z3491⟩⟩,⟨⟨Z686,(R Z4791 u90 90),Z686,Z686⟩,⟨(R Z1657 u80 80),(R Z5371 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2432 107),(R (R Z6796 u4 4) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3665,(R Z7522 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4972,Z971,Z971⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R (R Z2876 u120 120) u127 127),Z6912,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4283 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5107 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5716 u127 127),Z2041,Z2041⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩,⟨⟨Z553,(R (R Z4579 u56 56) u120 120),Z553,Z553⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨Z2257,(R Z6729 u4 4),Z2257,Z2257⟩,⟨Z3531,(R (R Z7303 u80 80) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4827,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1713,Z1713⟩,⟨(R Z2480 u64 64),(R Z6818 u4 4),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4047 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),Z4995,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R (R Z5578 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6939 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4337 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R Z5141 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2079 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3386,Z7121,Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4706 u127 127),Z615,Z615⟩,⟨Z1560,(R (R Z5315 u90 90) u91 91),Z1560,Z1560⟩,⟨Z2332,(R Z6748 u4 4),Z2332,Z2332⟩,⟨Z3575,(R Z7406 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z773,Z4878,Z773,Z773⟩,⟨(R u114 Z1754 114),(R Z5433 u91 91),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2614,(R (R Z6845 u4 4) u28 28),Z2614,Z2614⟩,⟨Z3760,(R Z7714 u108 108),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37546 ok37546)
