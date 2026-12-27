import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31537 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150539935839179931724) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 5460866824533992112136) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 7969930279830390702118) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 1695903) (lf 1103509461182251016) (lf 1695903) (lf 1695903)) (node (lf 172627486793754) (lf 1044936277747367944) (lf 172627486793754) (lf 172627486793754)) (node (lf 1826911) (lf 8191291228506517274698) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 10404369013426501156891) (lf 1130525562596212762) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11953940565910645915652) (lf 7305649324896429572116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13208364209916567371814) (lf 3539325)) (node (node (lf 15235080355) (lf 1130517867088445482) (lf 15235080355) (lf 15235080355)) (node (lf 119860593516738) (lf 111063023042592) (lf 119860593516738) (lf 119860593516738)) (lf 2023651) (lf 8265123215508996046876))) (node (node (node (lf 1409359877) (lf 8412724220483030745172) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 7969660047360073564168) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 8560145030894435418160) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455)) (node (node (lf 14026940557) (lf 1130507969470382092) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 666609712812425228) (lf 12684992669) (lf 12684992669)) (lf 53332690018337) (lf 3391829)) (node (node (lf 18143888236565) (lf 1130494776941264932) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 8560262109091584475156) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755045) (lf 102266124582956)) (node (node (lf 1026915284114751620) (lf 1103500667773452336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 7969741127546529169444) (lf 130306155323533) (lf 130306155323533)) (lf 206716307046488) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 747672307484590088) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956297300) (lf 999906881764573252) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326241)) (node (node (lf 12013723795) (lf 138001058529300) (lf 12013723795) (lf 12013723795)) (node (lf 105015844126878) (lf 6051225687487578062860) (lf 105015844126878) (lf 105015844126878)) (lf 6778806307) (lf 3514795)) (node (node (lf 4228128799) (lf 1130525563267301412) (lf 4228128799) (lf 4228128799)) (node (lf 15637995657) (lf 828759098526138390) (lf 15637995657) (lf 15637995657)) (lf 1630363545496207434) (lf 125358016593996)) (node (node (lf 2617548809) (lf 138004682702958) (lf 2617548809) (lf 2617548809)) (node (lf 14027448523) (lf 8191210142822503530532) (lf 14027448523) (lf 14027448523)) (lf 25502253148) (lf 8265006138411358617658))) (node (node (node (lf 95118293049477) (lf 1103478674856214536) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 7674593206973476683784) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 1044957171689521246) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 116558232961156) (lf 1130514567211335702) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 936849886958714892) (lf 5033730115) (lf 5033730115)) (lf 130307766132933) (lf 3252619)) (node (node (lf 53330676293661) (lf 1103496269055787046) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874766004360) (lf 828753601236353050) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 7449927727) (lf 1884262)) (node (node (lf 102816082649251) (lf 1130531063107223622) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448525) (lf 855785095410728998) (lf 14027448525) (lf 14027448525)) (lf 17249018081) (lf 7822338327135587500096)))) (node (node (node (node (lf 548883) (lf 119860458373196) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 6124949611188743929864) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 8560289140584953397286) (lf 48933972369429) (lf 48933972369429)) (lf 3260681)) (node (node (lf 1140957193) (lf 1103463281961631756) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276699) (lf 8191237149027105013768) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338079) (lf 8560262142076933308496) (lf 6510338079) (lf 6510338079)) (lf 3162443)) (node (node (lf 102814874558611) (lf 137999849668640) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 6494001592850987663380) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777063) (lf 3441023)) (node (node (lf 1351717) (lf 1103512761998884906) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 972885277557686304) (lf 44535388921869) (lf 44535388921869)) (lf 2056403) (lf 8412724189696705167388))) (node (node (node (lf 2483134469) (lf 9150611997831264501844) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 6124994647185017716744) (lf 7449485359) (lf 7449485359)) (node (lf 6376071239) (lf 7969903263730184568880) (lf 6376071239) (lf 6376071239)) (lf 3227925)) (node (node (lf 936845489248239752) (lf 1130525561656688652) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362592315) (lf 6493920523659648335884) (lf 4362592315) (lf 4362592315)) (lf 12986944728738600517712) (lf 3359063)) (node (node (lf 18143888187405) (lf 1130500274499485732) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165251) (lf 7010456384819777716246) (lf 13893165251) (lf 13893165251)) (lf 136904835916005) (lf 123156845821996)) (node (node (lf 1368103) (lf 1103512762401538096) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 7305703376888051138596) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303956300009) (lf 116559775957036))) (node (node (node (lf 1122313) (lf 1103458883646619656) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 6125057697579801018376) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 999907981276201030) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 1130517865612050452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691421881) (lf 747674506507845644) (lf 106115691421881) (lf 106115691421881)) (lf 15504023779) (lf 3506533)) (node (node (lf 6375596059) (lf 1130496976098770982) (lf 6375596059) (lf 6375596059)) (node (lf 15638143173) (lf 891813891356016662) (lf 15638143173) (lf 15638143173)) (lf 1941613) (lf 125358553464916)) (node (node (lf 7046750217) (lf 1130517868430622782) (lf 7046750217) (lf 7046750217)) (node (lf 13893198023) (lf 8191291207615796346916) (lf 13893198023) (lf 13893198023)) (lf 2105589) (lf 9150449853951027707962))) (node (node (node (lf 774704907479523460) (lf 1103486371437723656) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2523172) (lf 8191120055436793167880) (lf 2523172) (lf 2523172)) (node (lf 1126020317460381850) (lf 8191246185913173721150) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955)) (node (node (lf 2080563219) (lf 1130534358420930582) (lf 2080563219) (lf 2080563219)) (node (lf 13356277955) (lf 5682272796012252938260) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229124) (lf 3449251)) (node (node (lf 10625756967207516225552) (lf 1103509463195516966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5167996995) (lf 792723697592205344) (lf 5167996995) (lf 5167996995)) (lf 131407076245678) (lf 8043555121041219354652)) (node (node (lf 102266125508770) (lf 1130525565817438282) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027432081) (lf 936849888703545382) (lf 14027432081) (lf 14027432081)) (lf 3162371) (lf 116561118134336)))) (node (node (node (node (lf 1335429) (lf 126457528238156) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 5534689829625983565832) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 855785096081817648) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 2214731785) (lf 137998104789004) (lf 2214731785) (lf 2214731785)) (node (lf 9224227824150620029082) (lf 7969930263337716285448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269373646) (lf 8781695136252470034526) (lf 123160269373646) (lf 123160269373646)) (lf 3342667)) (node (node (lf 120409073901723) (lf 16845832224) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609413) (lf 7969786154746709934100) (lf 15369609413) (lf 15369609413)) (lf 131407143297191) (lf 102265050841116)) (node (node (lf 6778363941) (lf 1103489672657010736) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1044949469739221024) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 7084387488397454164012))) (node (node (node (lf 4630814725) (lf 123159932829786) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 7969669054559328321544) (lf 4228243495) (lf 4228243495)) (node (lf 5570617367) (lf 882809992917844030) (lf 5570617367) (lf 5570617367)) (lf 3195163)) (node (node (lf 5570207763) (lf 1130488178797658132) (lf 5570207763) (lf 5570207763)) (node (lf 4228341807) (lf 7305577262904345001996) (lf 4228341807) (lf 4228341807)) (lf 1153045214564909264) (lf 3391835)) (node (node (lf 86321998758028) (lf 1103489671851704356) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564253893) (lf 101165136347158) (lf 14564253893) (lf 14564253893)) (lf 136355080093924) (lf 119859250413626)) (node (node (lf 6912598055) (lf 138001998348358) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 855785095276511268) (lf 6376005711) (lf 6376005711)) (lf 9445854497302812360920) (lf 123156845821996))) (node (node (node (lf 42334217805837) (lf 1130488177992351752) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477615) (lf 7674584199774221926408) (lf 4362477615) (lf 4362477615)) (node (lf 52232909840411) (lf 999910180299456586) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 5704491029) (lf 1130493676490096662) (lf 5704491029) (lf 5704491029)) (node (lf 141300197695665) (lf 6494001588452941152268) (lf 141300197695665) (lf 141300197695665)) (lf 1876069) (lf 3391851)) (node (node (lf 10671579287) (lf 138001058676774) (lf 10671579287) (lf 10671579287)) (node (lf 14564335753) (lf 7305766419586253045782) (lf 14564335753) (lf 14564335753)) (lf 7315693645) (lf 125358956118106)) (node (node (lf 7046832137) (lf 1130512371275055172) (lf 7046832137) (lf 7046832137)) (node (lf 16040714439) (lf 8560289139485441769508) (lf 16040714439) (lf 16040714439)) (lf 2007229) (lf 8412670162993851039802))) (node (node (node (lf 918828892453707908) (lf 1103490769484300296) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228177943) (lf 7969786148149640167432) (lf 4228177943) (lf 4228177943)) (node (lf 6241869853) (lf 8191327254005001420868) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 1294487) (lf 1130496975293464602) (lf 1294487) (lf 1294487)) (node (lf 15235342531) (lf 6125012668180596998164) (lf 15235342531) (lf 15235342531)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 2885984291) (lf 1103478677137915946) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500821782594) (lf 101166210138144) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 811091) (lf 8043618171436002656284)) (node (node (lf 26941055131661) (lf 1103509466014089296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1071957877524906022) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 8412724209487914467392)))) (node (node (node (node (lf 1597603) (lf 8412697198885266473044) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 6124985639985762959368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 972878686393663536) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 5436088337) (lf 1130496974353940492) (lf 5436088337) (lf 5436088337)) (node (lf 12685107373) (lf 8560262102494514708488) (lf 12685107373) (lf 12685107373)) (lf 123160269275294) (lf 3244369)) (node (node (lf 981886983952629915) (lf 138002668584992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15369543813) (lf 999900282278887444) (lf 15369543813) (lf 15369543813)) (lf 9076843046387410583718) (lf 125354795368476)) (node (node (lf 125905692565667) (lf 1103492971191943216) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 6494001601647080685604) (lf 114912724082885) (lf 114912724082885)) (lf 2007253) (lf 7822338316140471222316))) (node (node (node (lf 13221568645) (lf 136354072559706) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 7010456377123196321800) (lf 11879702695) (lf 11879702695)) (node (lf 6510288981) (lf 999903583229689918) (lf 6510288981) (lf 6510288981)) (lf 3178785)) (node (node (lf 10403094675) (lf 1130494775867523092) (lf 10403094675) (lf 10403094675)) (node (lf 105565935583406) (lf 8191020978444014092300) (lf 105565935583406) (lf 105565935583406)) (lf 140752589619408) (lf 3318163)) (node (node (lf 103364630315148) (lf 1130514568150859812) (lf 103364630315148) (lf 103364630315148)) (node (lf 15638077639) (lf 7969732112650693017622) (lf 15638077639) (lf 15638077639)) (lf 7449894987) (lf 126456722931776)) (node (node (lf 15436406946) (lf 134704671424600) (lf 15436406946) (lf 15436406946)) (node (lf 7449731147) (lf 999900283352629284) (lf 7449731147) (lf 7449731147)) (lf 9445854496202495295672) (lf 126455380754476))) (node (node (node (lf 9887797121271134814221) (lf 1130493675550572552) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 106114751766673) (lf 6494001586253917896712) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287955624935450) (lf 1044949475108126800) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3473717)) (node (node (lf 117108525670533) (lf 1130500273559961622) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231119024) (lf 8191147079233580695564) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13134568226422340206660) (lf 3359091)) (node (node (lf 14966579351) (lf 1103490771497566246) (lf 14966579351) (lf 14966579351)) (node (lf 972891882010476680) (lf 8560226081394077073430) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906480301) (lf 126458870415456)) (node (node (lf 3959808043) (lf 1130514570432561222) (lf 3959808043) (lf 3959808043)) (node (lf 12396644407632502292496) (lf 7305703377987562766374) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 25636487262) (lf 119859250413626))) (node (node (node (lf 1302673) (lf 1130517864806744072) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 891813890416492552) (lf 16644571321) (lf 16644571321)) (node (lf 6241820749) (lf 8781560015069509140550) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 50031738724379) (lf 1130511268944838682) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 101165002129428) (lf 1613893) (lf 1613893)) (lf 61029942616103) (lf 3416479)) (node (node (lf 12013838499) (lf 1103489672254357546) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300482) (lf 101166881308704) (lf 981897982156300482) (lf 981897982156300482)) (lf 2007267) (lf 112160655638556)) (node (node (lf 11068532857727317475340) (lf 1130531064717836382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 745555) (lf 8191246172719034187814) (lf 745555) (lf 745555)) (lf 3326211) (lf 126456722931776))))) (node (node (node (node (node (lf 286725) (lf 8265123241897275113548) (lf 286725) (lf 286725)) (node (lf 130303739125925) (lf 5682227753418909384712) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 8191291208715307974694) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 1695919) (lf 1130531058946473992) (lf 1695919) (lf 1695919)) (node (lf 172627285327898) (lf 1071957875511640072) (lf 172627285327898) (lf 172627285327898)) (node (lf 6510338139) (lf 8191327257303536304202) (lf 6510338139) (lf 6510338139)) (lf 3227975)) (node (node (lf 10404369013426501148690) (lf 1130531060154433562) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11953940565911115702276) (lf 7969732111551181389844) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 131407277777123) (lf 3359103)) (node (node (lf 12013887651) (lf 1103503965905731626) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 122058139484192) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 8412697168098940895260))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 8559955857719852957704) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 8191237171017337569328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 11879456905) (lf 1130512367516958732) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 6051198665889813790732) (lf 1564735) (lf 1564735)) (lf 53332689952801) (lf 3424597)) (node (node (lf 18143888236557) (lf 1103475378200330276) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 6125012669280108625942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274597) (lf 105564659515436)) (node (node (lf 125355399856260) (lf 1130525564072607792) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697860) (lf 8191102056431446442020) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 25233924200) (lf 9150503889449974857772))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 792708304429383688) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 1071964475802632260) (lf 15101272277) (lf 15101272277)) (lf 3408169)) (node (node (lf 14161207443) (lf 1130507970007253012) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 6125012663782550487052) (lf 1581121) (lf 1581121)) (lf 843875) (lf 3375461)) (node (node (lf 6375612447) (lf 1103509463061299236) (lf 6375612447) (lf 6375612447)) (node (lf 14564335813) (lf 7305703369191469744150) (lf 14564335813) (lf 14564335813)) (lf 1630363545496207402) (lf 126457528238156)) (node (node (lf 7046750245) (lf 1130511271360757822) (lf 7046750245) (lf 7046750245)) (node (lf 14027448519) (lf 8191237164420267802660) (lf 14027448519) (lf 14027448519)) (lf 2105595) (lf 8412580091001303466042))) (node (node (node (lf 112710479093893) (lf 1130500272620437512) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 7969741112153366380552) (lf 105564995944592) (lf 105564995944592)) (node (lf 1126021967331868874) (lf 1071978769453793374) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522871)) (node (node (lf 954848892909928580) (lf 1130517865746268182) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5570601027) (lf 999900281742016524) (lf 5570601027) (lf 5570601027)) (lf 130307766132901) (lf 3375481)) (node (node (lf 10625612834976808796176) (lf 1130517866820010022) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 936849887898239002) (lf 1663051) (lf 1663051)) (lf 909391) (lf 2031736)) (node (node (lf 837765199746654370) (lf 1103512763877933126) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 123709085573325) (lf 882806693175001126) (lf 123709085573325) (lf 123709085573325)) (lf 17249018049) (lf 8265060184905422045248)))) (node (node (node (node (lf 548899) (lf 123158993305676) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 6493884492663606050824) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 8781650069469870669862) (lf 51132995624981) (lf 51132995624981)) (lf 3326217)) (node (node (lf 2214731789) (lf 1130484879725854732) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 7969885227341442498568) (lf 105015911211163) (lf 105015911211163)) (node (lf 778331) (lf 8560289163674697580624) (lf 778331) (lf 778331)) (lf 3195211)) (node (node (lf 120407060603027) (lf 138000118136864) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 828753600833699860) (lf 125907840311491) (lf 125907840311491)) (lf 128108608413863) (lf 3506559)) (node (node (lf 3020202019) (lf 1130534359763107882) (lf 3020202019) (lf 3020202019)) (node (lf 42336231399437) (lf 999906875724562464) (lf 42336231399437) (lf 42336231399437)) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 6493929528659879837704) (lf 3154468903) (lf 3154468903)) (node (lf 6376071191) (lf 7969930285327948841008) (lf 6376071191) (lf 6376071191)) (lf 3277077)) (node (node (lf 1204243) (lf 1103509461450686476) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 828743704692031500) (lf 4362592303) (lf 4362592303)) (lf 12986944728738600517664) (lf 3211609)) (node (node (lf 51129505521677) (lf 134702523777060) (lf 51129505521677) (lf 51129505521677)) (node (lf 15503843527) (lf 7969687076654419230742) (lf 15503843527) (lf 15503843527)) (lf 15638257893) (lf 125355869110316)) (node (node (lf 319523) (lf 1130534360165761072) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 7969786163542802956324) (lf 1695823) (lf 1695823)) (lf 136905775456441) (lf 8486484153190006341676))) (node (node (node (lf 145136608681988) (lf 1130480481410842632) (lf 145136608681988) (lf 145136608681988)) (node (lf 8781505959783715651750) (lf 6493992579054663139336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 1044943977549987910) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 1220629) (lf 1130534358286712852) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 101164465258508) (lf 106115691389105) (lf 106115691389105)) (lf 15369789635) (lf 3539301)) (node (node (lf 4228112407) (lf 1103478676869480486) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 936849887629803542) (lf 14564237449) (lf 14564237449)) (lf 893029) (lf 126458065109076)) (node (node (lf 3288637449) (lf 1130525565012131902) (lf 3288637449) (lf 3288637449)) (node (lf 14966972619) (lf 8560226089090658467876) (lf 14966972619) (lf 14966972619)) (lf 2105581) (lf 8043699252721969889338))) (node (node (node (lf 918820095555379332) (lf 1130507969201946632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2523156) (lf 828759097586614280) (lf 2523156) (lf 2523156)) (node (lf 6510321755) (lf 8191327250706466537534) (lf 6510321755) (lf 6510321755)) (lf 3350935)) (node (node (lf 10604437650) (lf 137999044313114) (lf 10604437650) (lf 10604437650)) (node (lf 13624713411) (lf 675621310113693716) (lf 13624713411) (lf 13624713411)) (lf 9003074085041039229092) (lf 3473785)) (node (node (lf 10625756967207516209168) (lf 1130531060959739942) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6107537483) (lf 999889283538255904) (lf 6107537483) (lf 6107537483)) (lf 16040706222) (lf 8412490002516081475612)) (node (node (lf 102266259726498) (lf 1130531063375659082) (lf 102266259726498) (lf 102266259726498)) (node (lf 123709085556881) (lf 972878685722574886) (lf 123709085556881) (lf 123709085556881)) (lf 3187075) (lf 8265123235300205346880)))) (node (node (node (node (lf 1597573) (lf 9150621000632472748108) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 5682263782215928414216) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731908) (lf 891813893100847152) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3260685)) (node (node (lf 3288473609) (lf 1130493675819008012) (lf 3288473609) (lf 3288473609)) (node (lf 9224227824150619963546) (lf 8191291192222633558024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1008928926708908190) (lf 3490125)) (node (node (lf 120409073868947) (lf 138001460477984) (lf 120409073868947) (lf 120409073868947)) (node (lf 13758931077) (lf 8560081965106489327636) (lf 13758931077) (lf 13758931077)) (lf 9076870068535266394310) (lf 116558702215196)) (node (node (lf 827429) (lf 1130511270421233712) (lf 827429) (lf 827429)) (node (lf 59928820162573) (lf 1071971067906097184) (lf 59928820162573) (lf 59928820162573)) (lf 9224480056518695862450) (lf 8043618180232095678508))) (node (node (node (lf 9463472261) (lf 9150593986731289870426) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 8559964864919107715080) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 891817192172601406) (lf 6375923735) (lf 6375923735)) (lf 3244315)) (node (node (lf 1812127763) (lf 137998641659924) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 7453151215494289850380) (lf 106115691405487) (lf 106115691405487)) (lf 123709958062288) (lf 3440987)) (node (node (lf 103364630364308) (lf 1130511269615927332) (lf 103364630364308) (lf 103364630364308)) (node (lf 15637995717) (lf 6125057705276382412822) (lf 15637995717) (lf 15637995717)) (lf 7449976907) (lf 125356808634426)) (node (node (lf 127005338427555) (lf 138002266783818) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 891813892295540772) (lf 7449747535) (lf 7449747535)) (lf 9445854497302812360888) (lf 9150593961442522431532))) (node (node (node (lf 9887652997286160605188) (lf 134699301470216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362477613) (lf 7969732104954111623176) (lf 4362477613) (lf 4362477613)) (node (lf 50033349713947) (lf 1071967774337515594) (lf 50033349713947) (lf 50033349713947)) (lf 3375413)) (node (node (lf 5704425477) (lf 1130494776001740822) (lf 5704425477) (lf 5704425477)) (node (lf 869299194305118384) (lf 828753600296828940) (lf 869299194305118384) (lf 869299194305118384)) (lf 57731139264581) (lf 3457387)) (node (node (lf 12819095707) (lf 1130507971215212582) (lf 12819095707) (lf 12819095707)) (node (lf 15638077577) (lf 7969849206241004863510) (lf 15638077577) (lf 15638077577)) (lf 7315693613) (lf 126458467762266)) (node (node (lf 1333122666856742920) (lf 1130525565414785092) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040845519) (lf 828755801064947750) (lf 16040845519) (lf 16040845519)) (lf 1941693) (lf 116560715481146))) (node (node (node (lf 385041) (lf 1130512367248523272) (lf 385041) (lf 385041)) (node (lf 20804255782) (lf 8191147077034557440008) (lf 20804255782) (lf 20804255782)) (node (lf 6510321749) (lf 8560262135479863541828) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1269787) (lf 1130500273828397082) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 828747003763834900) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 3219847)) (node (node (lf 2886000675) (lf 1130500274902138922) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 936839987327189024) (lf 120410416455883) (lf 120410416455883)) (lf 24831082578) (lf 8043645193033766928412)) (node (node (lf 24741897609229) (lf 1130531063778312272) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 8191210143922015158310) (lf 696403) (lf 696403)) (lf 3260675) (lf 8486511185782886891584)))) (node (node (node (node (lf 106663500726404) (lf 8486484175180238897236) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 6493920521460625080328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 999900284157935664) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 5436219409) (lf 1103478675124649996) (lf 5436219409) (lf 5436219409)) (node (lf 12685107357) (lf 8560289124092278980616) (lf 12685107357) (lf 12685107357)) (lf 122610177917086) (lf 3260753)) (node (node (lf 981886983818403986) (lf 138003608223776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125908377247941) (lf 1071957876316946452) (lf 125908377247941) (lf 125908377247941)) (lf 9076870068535266164902) (lf 126454307012636)) (node (node (lf 125905692565637) (lf 1130514568956166192) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 828753601907441700) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 8043699245025388494892))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 7305604282303086018568) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 1071961177267748926) (lf 8120901717) (lf 8120901717)) (lf 3211553)) (node (node (lf 12013707411) (lf 1130496974890811412) (lf 12013707411) (lf 12013707411)) (node (lf 105565935583390) (lf 8559955859918876213260) (lf 105565935583390) (lf 105565935583390)) (lf 1859683) (lf 3408225)) (node (node (lf 1302559) (lf 1130517866685792292) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 8191093041535610290198) (lf 14027382921) (lf 14027382921)) (lf 7449894955) (lf 1572928)) (node (node (lf 15436464295) (lf 138003608961118) (lf 15436464295) (lf 15436464295)) (node (lf 6375989319) (lf 1044936279626416164) (lf 6375989319) (lf 6375989319)) (lf 2056411) (lf 136350985551916))) (node (node (node (lf 95118293082253) (lf 1103473177297993736) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 828753600028393480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765561280206010400794) (lf 999917876880851032) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3506485)) (node (node (lf 85771907383428) (lf 138001058545686) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620096901296) (lf 8560081960708442816524) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13134568226422340206628) (lf 3391859)) (node (node (lf 14966841503) (lf 1130512369261789222) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476048404616) (lf 738675003700281370) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 130307430383788) (lf 1835104)) (node (node (lf 10994520702001000833058) (lf 1130517868967493702) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1513254010252525584) (lf 7969786164642314584102) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 25636487230) (lf 8412724206189379584058))) (node (node (node (lf 1433745) (lf 1103500665089097736) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 936849886690279432) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 8560226107782356140102) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 50031738740763) (lf 1130512368456482842) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 936830091722489876) (lf 55531042086981) (lf 55531042086981)) (lf 57731273252903) (lf 3441021)) (node (node (lf 15235063971) (lf 1103490771766001706) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532354) (lf 1044931877552914464) (lf 113263389532354) (lf 113263389532354)) (lf 2007251) (lf 8043735265026314502172)) (node (node (lf 97318390292645) (lf 1130534363252768862) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 8560181054193896308774) (lf 14698586323) (lf 14698586323)) (lf 3350935) (lf 8043735291414593568844))))) (node (node (node (node (node (lf 548869) (lf 8412697194487219961932) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 630578716770140168) (lf 103915460059277) (lf 103915460059277)) (node (lf 981901281160872082) (lf 8560226090190170095654) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211529)) (node (node (lf 113261375897744) (lf 1103512759717183496) (lf 113261375897744) (lf 113261375897744)) (node (lf 105016045559979) (lf 8191210127429340741640) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338139) (lf 8560289160376162697290) (lf 6510338139) (lf 6510338139)) (lf 3293511)) (node (node (lf 102815008792731) (lf 1130534358689366042) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295802051) (lf 8191093040436098662420) (lf 14295802051) (lf 14295802051)) (lf 135805726957799) (lf 3383707)) (node (node (lf 15235113123) (lf 1130525563669954602) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 127555697704992) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 8486484144393913319452))) (node (node (node (lf 4630585349) (lf 9150593983432754987092) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 5682272789415183171592) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 8191246178216592326704) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178773)) (node (node (lf 14026940553) (lf 1130514566540247052) (lf 14026940553) (lf 14026940553)) (node (lf 4362592315) (lf 6124985642184786214924) (lf 4362592315) (lf 4362592315)) (lf 53332555735073) (lf 3490133)) (node (node (lf 51129505521691) (lf 1130496975964553252) (lf 51129505521691) (lf 51129505521691)) (node (lf 1630279) (lf 6493947550754970746902) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 116559775957036)) (node (node (lf 1026915284114751620) (lf 1103509463866605616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 8560036937906308562980) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 25233924184) (lf 8043735273822407524396))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 101164196823048) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 936857586492899398) (lf 136904298930389) (lf 136904298930389)) (lf 3457321)) (node (node (lf 12013756563) (lf 1130512368053829652) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 828747003226963980) (lf 35738356162593) (lf 35738356162593)) (lf 6913024035) (lf 3391845)) (node (node (lf 2080595991) (lf 1103512761596231716) (lf 2080595991) (lf 2080595991)) (node (lf 15638077637) (lf 8191147084731138834454) (lf 15638077637) (lf 15638077637)) (lf 1630362445313294378) (lf 1671244)) (node (node (lf 3288653833) (lf 1130512370872401982) (lf 3288653833) (lf 3288653833)) (node (lf 14966989007) (lf 7969885242734605287460) (lf 14966989007) (lf 14966989007)) (lf 2056429) (lf 8486367067296275890234))) (node (node (node (lf 112711552835717) (lf 134702523547656) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 8191102041038283653128) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 1071984267011932264) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359035)) (node (node (lf 116558702747780) (lf 1130525562327777302) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033746499) (lf 8191246158425383026700) (lf 5033746499) (lf 5033746499)) (lf 128108474179749) (lf 3408249)) (node (node (lf 10625756950164884652048) (lf 1103500667102363686) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5302231115) (lf 8781650062872800903194) (lf 5302231115) (lf 5302231115)) (lf 16040902862) (lf 7084324429206577840156)) (node (node (lf 95669055742114) (lf 1130534361642156102) (lf 95669055742114) (lf 95669055742114)) (node (lf 15101206735) (lf 891813892429758502) (lf 15101206735) (lf 15101206735)) (lf 17248821441) (lf 8486421113790339317824)))) (node (node (node (node (lf 1161964990027153412) (lf 9150593979034708475980) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577765) (lf 8190984947447971807240) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 8191291210914331230250) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 3288473613) (lf 1130485979237498892) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 8560181037701221892104) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 8781650092559614853200) (lf 123710025195727) (lf 123710025195727)) (lf 3244363)) (node (node (lf 120409073885339) (lf 134701985955872) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 7010510426915794632724) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 3539327)) (node (node (lf 6778298403) (lf 134702523875376) (lf 6778298403) (lf 6778298403)) (node (lf 51132727140421) (lf 972888576092618784) (lf 51132727140421) (lf 51132727140421)) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 2483200005) (lf 136353669906516) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 828744803935240200) (lf 4228243499) (lf 4228243499)) (node (lf 5973270551) (lf 8191291214212866113584) (lf 5973270551) (lf 5973270551)) (lf 3326229)) (node (node (lf 1543675923) (lf 1130534357749841932) (lf 1543675923) (lf 1543675923)) (node (lf 532543) (lf 7010429357724455305228) (lf 532543) (lf 532543)) (lf 123710025179345) (lf 3227993)) (node (node (lf 86322065875085) (lf 138001058660388) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250626) (lf 8559982887014198624278) (lf 126457663250626) (lf 126457663250626)) (lf 16712016103) (lf 1409068)) (node (node (lf 385063) (lf 134703329247300) (lf 385063) (lf 385063)) (node (lf 5436465227) (lf 8191147092427720228900) (lf 5436465227) (lf 5436465227)) (lf 141303956185305) (lf 119858310889516))) (node (node (node (lf 9664798852) (lf 1130484879457419272) (lf 9664798852) (lf 9664798852)) (node (lf 1450033) (lf 828752500516749320) (lf 1450033) (lf 1450033)) (node (lf 52233044189259) (lf 1071965575314260038) (lf 52233044189259) (lf 52233044189259)) (lf 3309867)) (node (node (lf 1946329107) (lf 1130488178931875862) (lf 1946329107) (lf 1946329107)) (node (lf 141300197744825) (lf 6125057699778824273932) (lf 141300197744825) (lf 141300197744825)) (lf 15369789603) (lf 3457383)) (node (node (lf 6375596055) (lf 1130500274633703462) (lf 6375596055) (lf 6375596055)) (node (lf 15637979273) (lf 999900282413105174) (lf 15637979273) (lf 15637979273)) (lf 893005) (lf 1736788)) (node (node (lf 7046832165) (lf 1130531062570352702) (lf 7046832165) (lf 7046832165)) (node (lf 16040714443) (lf 8191327236412815376420) (lf 16040714443) (lf 16040714443)) (lf 2105533) (lf 8486421110491804434490))) (node (node (node (lf 918828891648401540) (lf 1103489669972656136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 20669825044) (lf 7010555456314998652936) (lf 20669825044) (lf 20669825044)) (node (lf 6241869909) (lf 8191246189211708604484) (lf 6241869909) (lf 6241869909)) (lf 3375425)) (node (node (lf 10604437650) (lf 1130493676758532122) (lf 10604437650) (lf 10604437650)) (node (lf 13624729795) (lf 6051207677487115059220) (lf 13624729795) (lf 13624729795)) (lf 9003056068993060733092) (lf 3506553)) (node (node (lf 1335331) (lf 1103512761730449446) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 1044925280483049504) (lf 6107553867) (lf 6107553867)) (lf 131407076245678) (lf 94568469331996)) (node (node (lf 1417261) (lf 1130534361910591562) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 999900283486847014) (lf 15101206673) (lf 15101206673)) (lf 3195139) (lf 8486484164185122619456)))) (node (node (node (node (lf 1335443) (lf 136353133035596) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 666607513789169672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200349672429731860) (lf 909828291610361904) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3293453)) (node (node (lf 5435957257) (lf 1103473177566429196) (lf 5435957257) (lf 5435957257)) (node (lf 9224218816401005428890) (lf 8560226073697495678984) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123160269373598) (lf 3178833)) (node (node (lf 837756402579759250) (lf 138001997414432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15369674949) (lf 855785094202769428) (lf 15369674949) (lf 15369674949)) (lf 9076870068535266394278) (lf 119857237147676)) (node (node (lf 3020201989) (lf 1103490772168654896) (lf 3020201989) (lf 3020201989)) (node (lf 100344827939109294114947140) (lf 1044953867785797664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2040053) (lf 102266124582956))) (node (node (node (lf 10000343173) (lf 125358956118106) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 693629111553441800) (lf 7449600047) (lf 7449600047)) (node (lf 1540282755513466950) (lf 936853188446388286) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 3277083)) (node (node (lf 5570256915) (lf 1130493676355878932) (lf 5570256915) (lf 5570256915)) (node (lf 106115691405471) (lf 7674512144379207122956) (lf 106115691405471) (lf 106115691405471)) (lf 140752589668568) (lf 3490139)) (node (node (lf 103364630364300) (lf 1103490771363348516) (lf 103364630364300) (lf 103364630364300)) (node (lf 13356277897) (lf 6493992586751244533782) (lf 13356277897) (lf 13356277897)) (lf 7449976875) (lf 1523770)) (node (node (lf 11678310562) (lf 134704134553680) (lf 11678310562) (lf 11678310562)) (node (lf 5302214727) (lf 936849888569327652) (lf 5302214727) (lf 5302214727)) (lf 9445854497302812229816) (lf 125355869110316))) (node (node (node (lf 9887797112474236461060) (lf 137997836353544) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11215908654132681342992) (lf 8191093033839028895752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287955625001034) (lf 972891881070067792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3391797)) (node (node (lf 10182981046450943836164) (lf 1130496975025029142) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027620231151800) (lf 8191102043237306908684) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 59930430971973) (lf 3285391)) (node (node (lf 14966579355) (lf 1103489671985922086) (lf 14966579355) (lf 14966579355)) (node (lf 15638143113) (lf 8191210135125922136086) (lf 15638143113) (lf 15638143113)) (lf 15906676941) (lf 1785946)) (node (node (lf 1400875) (lf 1103509465208782916) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 828759099599880230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153058959936815292) (lf 8265123232001670463546))) (node (node (node (lf 647215) (lf 1130514566271811592) (lf 647215) (lf 647215)) (node (lf 1573049) (lf 8560081958509419560968) (lf 1573049) (lf 1573049)) (node (lf 6510321741) (lf 7674755370644922777670) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 32437539397651) (lf 138001058578458) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 738671705165398036) (lf 15235375299) (lf 15235375299)) (lf 61029942616163) (lf 3375485)) (node (node (lf 11208532131) (lf 138001058709546) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 1044926379994693664) (lf 120410282221763) (lf 120410282221763)) (lf 2023669) (lf 8043699236229295472668)) (node (node (lf 26941055082509) (lf 1130534362313244752) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8560145025396877279270) (lf 6107603027) (lf 6107603027)) (lf 3285391) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 119860995244116) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 7010429355525432049672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307415701) (lf 1044936280431722544) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 9731940489) (lf 1130500272888872972) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 5534689831825006821388) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3342673)) (node (node (lf 981886983952621714) (lf 138004682096672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 117111747289221) (lf 7674755343157132083220) (lf 117111747289221) (lf 117111747289221)) (lf 9076870067985174806694) (lf 1277980)) (node (node (lf 94569074278532) (lf 1103496269726875696) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 7305658340891777351716) (lf 112713566560397) (lf 112713566560397)) (lf 16645021926) (lf 8265060173910305767468))) (node (node (node (lf 11074117765) (lf 9150612004428334268512) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 7969687068957837836296) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 909834889216999492) (lf 8120967257) (lf 8120967257)) (lf 3244321)) (node (node (lf 14161191059) (lf 1130500273425743892) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299262110) (lf 8781316788803793485836) (lf 864796144299262110) (lf 864796144299262110)) (lf 6913040483) (lf 3440993)) (node (node (lf 2214846491) (lf 1103500666968145956) (lf 2214846491) (lf 2214846491)) (node (lf 15638143175) (lf 6494001593950499291158) (lf 15638143175) (lf 15638143175)) (lf 7449698347) (lf 116561923440716)) (node (node (lf 126455515504802) (lf 134705745166440) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731143) (lf 1071957877390688292) (lf 7449731143) (lf 7449731143)) (lf 2056379) (lf 7822284280641524072506))) (node (node (node (lf 112710479126669) (lf 1130494775062216712) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 7010510420318724866056) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 1044953873154637912) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 954848892909928580) (lf 1130507970141470742) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 882806691430170636) (lf 1597507) (lf 1597507)) (lf 13134550210374361710628) (lf 3424627)) (node (node (lf 999903581552459926) (lf 1103492970520854566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044953874094915720) (lf 747682203089240090) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1957999) (lf 126459138850916)) (node (node (lf 102816082665643) (lf 1130525565549002822) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513262256791076880) (lf 8191147093527231856678) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 25636356158) (lf 123157785346106))) (node (node (node (lf 1695889) (lf 1130522262853320712) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 972878683709308936) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 8560289158177139441734) (lf 6241755165) (lf 6241755165)) (lf 3342661)) (node (node (lf 10404224882845128286226) (lf 1130514567479771162) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11953868503918561476612) (lf 999880487445200916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 61029808136231) (lf 3473789)) (node (node (lf 11476983971) (lf 1130512369530224682) (lf 11476983971) (lf 11476983971)) (node (lf 119860593524939) (lf 107764488110112) (lf 119860593524939) (lf 119860593524939)) (lf 2007219) (lf 8265096193911231774748)) (node (node (lf 97318390292621) (lf 1103512766159634536) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 7969903258232626429990) (lf 14295916739) (lf 14295916739)) (lf 3449251) (lf 8265096220299510841420))))) (node (node (node (node (node (lf 286739) (lf 8486484170782192386124) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 6051162634893771505672) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 8191327237512327004198) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 1187857) (lf 1130534357481406472) (lf 1187857) (lf 1187857)) (node (lf 105015911276715) (lf 8560145008904202862600) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 8191327260602071187536) (lf 794719) (lf 794719)) (lf 3342663)) (node (node (lf 120407194837147) (lf 137999715434528) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369543875) (lf 8560027921910960783380) (lf 15369543875) (lf 15369543875)) (lf 131407277777095) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 1130531061228175402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 936856480001851424) (lf 51132727140427) (lf 51132727140427)) (lf 2056419) (lf 119857237147676))) (node (node (node (lf 1409392645) (lf 125358553464916) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 6051207670890045292552) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070629994644) (lf 8560181059691454447664) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195157)) (node (node (lf 14027202705) (lf 1130517865075179532) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244527) (lf 6272559594774731063308) (lf 35738356244527) (lf 35738356244527)) (lf 53332287299617) (lf 3539285)) (node (node (lf 15944730714125) (lf 1103478676735262756) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229558850871362) (lf 828747003898052630) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 8121032805) (lf 119858310889516)) (node (node (lf 125355869642884) (lf 1130531061630828592) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062962225558880396) (lf 828759099465662500) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716307046488) (lf 8412670155297269645356))) (node (node (node (lf 7231862348606289805445) (lf 136354877866086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 1044909887320227848) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 972886383511928902) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 14161240211) (lf 1130514567077117972) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 738667307118886924) (lf 175926223028272) (lf 175926223028272)) (lf 811075) (lf 3457381)) (node (node (lf 4228112411) (lf 1130534359360454692) (lf 4228112411) (lf 4228112411)) (node (lf 14027366537) (lf 855785094336987158) (lf 14027366537) (lf 14027366537)) (lf 1630363544824922154) (lf 119860995244116)) (node (node (lf 7046832167) (lf 1130514569895690302) (lf 7046832167) (lf 7046832167)) (node (lf 16040730831) (lf 8191246171619522560036) (lf 16040730831) (lf 16040730831)) (lf 2056381) (lf 105565599039546))) (node (node (node (lf 112711552966797) (lf 138001058430984) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 8560036922513145774088) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331803290) (lf 7969885257028256448574) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3391803)) (node (node (lf 1237015) (lf 1130531059885998102) (lf 1237015) (lf 1237015)) (node (lf 5570617411) (lf 8191327223218675843084) (lf 5570617411) (lf 5570617411)) (lf 130307497435301) (lf 3424633)) (node (node (lf 87046201075363972919820304) (lf 1130525563401519142) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 747687700647411744) (lf 50032947060803) (lf 50032947060803)) (lf 16040902830) (lf 7527046286976412385308)) (node (node (lf 102266259734699) (lf 1130517869235929162) (lf 102266259734699) (lf 102266259734699)) (node (lf 15101206733) (lf 909828290939273254) (lf 15101206733) (lf 15101206733)) (lf 141303889002688) (lf 8043735284817523802176)))) (node (node (node (node (lf 1204357) (lf 125358016593996) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8559919828922833928200) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 8560289142783976652842) (lf 51133264076869) (lf 51133264076869)) (lf 3195149)) (node (node (lf 5435957261) (lf 1130488178260787212) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 7969903241739952013320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195679) (lf 8560289168072744091736) (lf 123710025195679) (lf 123710025195679)) (lf 3260747)) (node (node (lf 102815008776339) (lf 138000520839200) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295867589) (lf 8560036929110215540756) (lf 14295867589) (lf 14295867589)) (lf 135805726941383) (lf 94568469331996)) (node (node (lf 368677) (lf 1130507971886301232) (lf 368677) (lf 368677)) (node (lf 59928820162629) (lf 999910174259494944) (lf 59928820162629) (lf 59928820162629)) (lf 1859763) (lf 126454307012636))) (node (node (node (lf 4630683653) (lf 8412724223781565628506) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 7010438362724686807048) (lf 7449468971) (lf 7449468971)) (node (lf 6376022087) (lf 8191327243009885143088) (lf 6376022087) (lf 6376022087)) (lf 3162395)) (node (node (lf 1812111379) (lf 1130485979774369812) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 7231790286609372577804) (lf 516155) (lf 516155)) (lf 141302345490641) (lf 3359067)) (node (node (lf 103914386137229) (lf 1130507971080994852) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027382981) (lf 747680004065984534) (lf 14027382981) (lf 14027382981)) (lf 16712016101) (lf 112162668904506)) (node (node (lf 843815) (lf 134703463465030) (lf 843815) (lf 843815)) (node (lf 5436465223) (lf 8560081973902582349860) (lf 5436465223) (lf 5436465223)) (lf 136904835801273) (lf 8412724198492798189612))) (node (node (node (lf 1155085) (lf 1130485978969063432) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 7305649318299359805448) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133398212635) (lf 936859785516154954) (lf 51133398212635) (lf 51133398212635)) (lf 3457325)) (node (node (lf 5704425491) (lf 137998775877654) (lf 5704425491) (lf 5704425491)) (node (lf 106115557171377) (lf 8560027917512914272268) (lf 106115557171377) (lf 106115557171377)) (lf 1035953273856082082) (lf 3359083)) (node (node (lf 6375858207) (lf 134702523793446) (lf 6375858207) (lf 6375858207)) (node (lf 15638143185) (lf 1071957876451164182) (lf 15638143185) (lf 15638143185)) (lf 892973) (lf 123159932829786)) (node (node (lf 7046733833) (lf 1130534361105285182) (lf 7046733833) (lf 7046733833)) (node (lf 14966972615) (lf 8560262117887677497380) (lf 14966972615) (lf 14966972615)) (lf 2007277) (lf 112162668904506))) (node (node (node (lf 918828892453732493) (lf 1130511267736879112) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 20669825044) (lf 7305703361494888349704) (lf 20669825044) (lf 20669825044)) (node (lf 6241869901) (lf 8191291225207982391364) (lf 6241869901) (lf 6241869901)) (lf 3408193)) (node (node (lf 1237138) (lf 1130494776270176282) (lf 1237138) (lf 1237138)) (node (lf 14161600707) (lf 6051225691885624573972) (lf 14161600707) (lf 14161600707)) (lf 9003074083391570215076) (lf 3539321)) (node (node (lf 2617548835) (lf 1130534359494672422) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 792724797103849504) (lf 6107521091) (lf 6107521091)) (lf 131407076245678) (lf 7527109337371195686940)) (node (node (lf 26941055131685) (lf 1130525566220091472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1044936279760633894) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3219847) (lf 119859653066816)))) (node (node (node (node (lf 1597587) (lf 8265123246295321624660) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 6051198663690790535176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 936849889374634032) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 3288604689) (lf 1130494775330652172) (lf 3288604689) (lf 3288604689)) (node (lf 12953559227) (lf 8191327221019652587528) (lf 12953559227) (lf 12953559227)) (lf 1008928926708908190) (lf 3211601)) (node (node (lf 981871590655615122) (lf 138002265882656) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14295801989) (lf 936849887495585812) (lf 14295801989) (lf 14295801989)) (lf 8781695141208057757862) (lf 123155772080156)) (node (node (lf 6778363941) (lf 1130512369932877872) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939107644646129676) (lf 1044957166320730144) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007269) (lf 8412580083304722071596))) (node (node (node (lf 11074084997) (lf 126458467762266) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 828747002958528520) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 972881985465417790) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 10134659219) (lf 1103473178103300116) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 7969660049559096819724) (lf 864796144299262110) (lf 864796144299262110)) (lf 140752589668560) (lf 3178845)) (node (node (lf 846763051944411276) (lf 1130512369127571492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564335815) (lf 828752501456273430) (lf 14564335815) (lf 14564335815)) (lf 7315480619) (lf 123158187999296)) (node (node (lf 126455515504802) (lf 138002669437008) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989323) (lf 972878685588357156) (lf 6375989323) (lf 6375989323)) (lf 9187586568371679461560) (lf 9150611975841031946284))) (node (node (node (lf 9887797121270329483268) (lf 1103472077786349576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751783085) (lf 8560027915313891016712) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955625000986) (lf 999913478834339920) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424565)) (node (node (lf 117108525670547) (lf 1103478675795738646) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231151792) (lf 8560036924712169029644) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 57731139018789) (lf 3482023)) (node (node (lf 12819095703) (lf 1130511269750145062) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874766020804) (lf 8191237156723686408214) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 15906676909) (lf 125359358771296)) (node (node (lf 3959791659) (lf 1130534361507938372) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 7010555472807673069606) (lf 1712209) (lf 1712209)) (lf 7449862207) (lf 8486484160886587736122))) (node (node (node (lf 1216014783430770704) (lf 1103496267042521096) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 2031801) (lf 855785093397463048) (lf 2031801) (lf 2031801)) (node (lf 6510321693) (lf 8191264204709729747014) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 50029725442067) (lf 1130507970409906202) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 747678904554356756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135) (lf 3391869)) (node (node (lf 11476967587) (lf 1130507971483648042) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 999892582073188384) (lf 120410416439491) (lf 120410416439491)) (lf 2056437) (lf 8265060165114212745244)) (node (node (lf 11068532859376786292772) (lf 1103509466550960216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933443) (lf 8191237165519779430438) (lf 5704933443) (lf 5704933443)) (lf 3318163) (lf 125357211287616)))) (node (node (node (node (lf 872488965) (lf 9150566961834990714964) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 7305577260705321746440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098997070630109380) (lf 1071957878195994672) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 11879456909) (lf 138001058463756) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 5682263784414951669772) (lf 12953559197) (lf 12953559197)) (lf 53332690018385) (lf 3375445)) (node (node (lf 1286173) (lf 1103473179177041956) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 8191291198819703324692) (lf 125907840311429) (lf 125907840311429)) (lf 1908841) (lf 136349911810076)) (node (node (lf 125355869642914) (lf 1130517867491098672) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724033677) (lf 7674593222366639472676) (lf 114912724033677) (lf 114912724033677)) (lf 2039929) (lf 8412634126500250615852))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 738665108095631368) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 936856486981271620) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 10403111059) (lf 134702523645972) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 8191029985643268849676) (lf 105565935485086) (lf 105565935485086)) (lf 827491) (lf 3490145)) (node (node (lf 2214846487) (lf 1103503965503078436) (lf 2214846487) (lf 2214846487)) (node (lf 14564253833) (lf 828753600967917590) (lf 14564253833) (lf 14564253833)) (lf 6644391979) (lf 123158993305676)) (node (node (lf 3288653861) (lf 134706147819630) (lf 3288653861) (lf 3288653861)) (node (lf 7449862223) (lf 7969849213937586257956) (lf 7449862223) (lf 7449862223)) (lf 893021) (lf 8043645209526441345082))) (node (node (node (lf 112711552868493) (lf 1130496974085505032) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 7305658325498614562824) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 1071975470918910040) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 116558702747794) (lf 1130512368188047382) (lf 116558702747794) (lf 116558702747794)) (node (lf 4765294659) (lf 909828289194442764) (lf 4765294659) (lf 4765294659)) (lf 13134568224772871192612) (lf 3506547)) (node (node (lf 53330676293663) (lf 1130514568285077542) (lf 53330676293663) (lf 53330676293663)) (node (lf 1044953874766020744) (lf 101165404782618) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 909415) (lf 1867876)) (node (node (lf 102815948431523) (lf 1103509465343000646) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513262256791060496) (lf 8560081975002093977638) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 210014103650366) (lf 126456320278586))) (node (node (node (lf 1433759) (lf 1130525561388253192) (lf 1433759) (lf 1433759)) (node (lf 172627486793770) (lf 999900281473581064) (lf 172627486793770) (lf 172627486793770)) (node (lf 105180088500219139439820828) (lf 8781650087062056714310) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3162439)) (node (node (lf 10404368998033204142098) (lf 1130517866014703642) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11953940561512599404548) (lf 7010501419716539875348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13208364209916567371846) (lf 3506557)) (node (node (lf 12013854883) (lf 1130514568553513002) (lf 12013854883) (lf 12013854883)) (node (lf 119860459299010) (lf 108863999754272) (lf 119860459299010) (lf 119860459299010)) (lf 2056439) (lf 116558702215196)) (node (node (lf 130304007577771) (lf 1130534363923857512) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 8191264187117543702566) (lf 14295916691) (lf 14295916691)) (lf 3547567) (lf 116561923440716))))))
set_option maxRecDepth 524288 in
private def p31537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366600a81ea9b2f09040f54d958b760ee41de8d93933633944cb4d918abe1ee26c7cce513b936061c487448bdf17d42f78d809b1b026c1d986509b0b36141d988789b1700d40264d89878202126c0cd691a8a09142e385bd0b76349c16081b50102056c0a98011003205d409a83811b02243c479889d125225cc4d1899b024611440f987689b03362429e8d81127136262e381350b76226449288f1121625fc4c281f5024611443b445ef848a34842f74d878abe1fe26c2c2291afa194603b862104aa17de2fb86509afb026c04988789a9701dc347c68f0c0517be2f78d47848a06d22f7c5c70b8a09146a382170bea16ec00880150032353c6bf8079010204ec0ad80690702047c2f781571a9517be00a8d4f002208bc6be85ef1b02360e29e899a8c6b1b5431a4d81839614f402688748bdf24a44768907128224e405980970bdd35fe1228d529afb09142de82c1003216ec0408157070235ee29e88e09a972354485897311e226144bf8097045202cc2f7c3bf0bdd351e2de8d7a8beb171c2e285bd0bea352c69b82451a8e085c6bdc17d03d535e60b8839f0736275c4f6803105c200326bbc2c302c535ce2de82cb057134de6a589471a6e349c4b781c11ae535d612082c09a8f16f46a34d739a82221a6a3cd47057135c616182b89adf09141604d6b9a4e01326a5cd370bea082c4d5803d1a4e348c6a5896e9a6f22b42fa8d69123a022c11d8d6b131635bc6b8815b02ae054c4fd88e9120a048c6968d371aaa01dc11581b512dd35c62fa8d69047616f46b84d6f8bea35a411d85bd1ade35c66a382bc9adf22b42fa891d002a353c48281231ad6262c2e385c5043a05d44b7822b0032022c69b85bb0102056c0ab838113f623a44f68d2d016617be22885ee9adb1bcc3184d6b915a17d46b4891d011634dc11d81ed0b7a16ec0fd81eb128e005400c80291a9e241409180530c1a17ac3178d6b057a02040ad8157070227ec47489ed0166114407f4d6b8bea351c6b4c5c70b8a16f410d821f048235926b3c21f1acb05dc0f54d638796126a33fc6f10cfd35861d7814900ee18642f586951abf120c1ec4d5d8c621bcc30d45ef81fe18c42f789c18c3601da2fac5f51381356e31c81649aab02cc6aa4d5980ee355e34786389a3f16f42dd81188beb16f468f85f513560b2c15e807904b517d66a2898b0bea07bc4a381f1115a00f468f891d1aae047c69380689aaf025c69b82231aa6056c0ab815313f623a44828d2d016601dc6aac6190c3617ac2f786390c62059424180fe9aa716f41604d51813a01326a7c1531a29352e0e28d4a9a9b02dc0754d4b809a221a6a4c63b1a731bcc31345f58bea16f41608d1f9a3e091411d896f135606fc0cf89468beb16ec69c8d45131601e40ad815702a627ec4748905016617d44f68ce5086627926a3c2cb138135162de8d3a9a870e6c1be4d418066013269fc7070da31be43684d3d8b7a16ec6994d3b8482079a69ccd371239067e0cf8011034d34de09d85bd0b7604f409f89051a6623a269ac49b13f534ce05f811c8d1f1bc430c45f5920a24746988d2d0b8e16f42dd84510f2607643b480ff026a04cc3188635007601b42f785f50706186c347837100ee0b8404c89d7073e27d2698c11f0242048c46588ad1a5f00ec0344d2d8b760eec1db8d2b93ca33944f64d1f9a4e34ac122823b12de26ac0e28d1f110d34ae69385bd0572347c44389c1059626ac0e281cb12de34a669089469a3f347c0264d278b7a349603c807b0581348e1228d2182ea06d268fc5c50b0e15dc01b803909dd347665285a09a37004c00c819c9a33176c300c7030c02345e37a85c09a2b16f42dd811c85770f3c24d42b9857601fc15c46638b320c3c20f45ff8bfe198a683cd070cc906060bf81810b2533f614f8cfc9a271654223852d0b61344602e83a88ce31b9432ac6f90ca917f637385fd0ce20b1a687c5eb0d2a0f6a686c0830931342e66a801a8cdb1804336465f8e0a197a684c7031a0f1c143294cd784d6195e2e08cd70cad34160d782728dbb1b742b946a38dd21a8a34fc69f0d5f1c143574d038ae61acc37486dc8d531c143544d018b7a0a44149826503c933fe374865699fb017409a4cfb8b0e15e465d4cf98482078a67bc23f03c933d62aa831b074533ce17e800d0cee1bc42f446bd89521b9c37486bc99e3165c20f4cef855a09ca676c17902ee3372675c29119ba05dc674c24103c9339e051804c99870bb46614ce587920bb41c04ce3816e036a670c80f102a148440845b98bc216e266fc0db002a068a14ac5bd05320a5266ec5bd0529336e03c807d0925336614e85d499af1ba437d4cd582f205ec2c94cd387960e02668c5b10b360cb2667c3d3010933362cd85b6999702dc06e4cc98b2a16e2663c6f10d29331611e856c99870f241bc44af895e1752660c87508a221fa24ac2eb1981124624a8081092133061cc83c106f132fe2e082c70dee1be43374cbd8542175265dc29f0ba932e6237836b0a9a32de22a85c10d5e32d638286f49967090c0f34cb18b46136c657c6e50d8b1be43624cad88de0dac22d4cab88d6115a654c3e507da0212653c5a30bb632963718ca38e0a1c0a650c0c7022d327e12381b4993b10f421d882299370ff41ff801a99330a9413f4c9782fa08fc0de4c9588d6120c649c3f908a9) (ReplayFast.packedGroup 6 0x34f46bb888d003e05544728e7902a6237411888cf012204ec03f80770c361bcc2f686190de218e430680790b7616f40d583690236047c0b18053058607b412d43699a7a233c04085bb002e02ac05c8381001a22bc4708369025201526bbcd3d02aa239473c815311ba08c44678091027601dc30c86f10c7237e40e088d11aee36ea73cc5bb076e0eec4708ce511bd39de1db80769c13263c13888d89aef047c69e813b11a2233c6bb8e089acb16f435cc23b1b95193635c864c925316f44948d6512e539d605b8e6e9cdb39b44824e5782ee395a739c4a30762331a738c69507b939be0ac80ec9cdb09f44c54e6b8702266a33dc6e10cf539a60bb821a8d0f19ac3434e6785960982732c5bd03fa079a731c23d0ad539866d880769cbf00f41008e5d82ee06726aec27d00ee357407e4cc780ee0f7466386189cb702444844e5992e609f44c7489f823e048c6dd889e9caf16f40fd81e89cab02dc6cf4e5384fa03f2727c0891c9d394600f8021116a222c6dd88bc9c9f014c0258e4d9bbe1842725c27d03b5392623583f91c8f120c22b4e458ad626aa71cc07f1c71385e70b80769c87345405c81389c33171c2dd85bd001e010401e8e189c830aa41634e3f846e07aa71ec5bd1c5538ee37c86669c7301e41304e37806a339a71ac09f1c4938ce34e866b0c2d38c632686b90c2938be04f820b04b538b611c82609b77027c1058dba9c5705f411f81ea9c5312742484e2791ca175c4744e258416097a711c239036938862d18e1f8b821b9437c86f68c8b1b5c3224e1d80ee1a3e347804a9c37003c0198e198272046a6accd5902cd385e36a861e9c2b01e46c54e13816e03ba708c23d1be5383e2b588e89c1b08e46904e0b837e24ba704c5c700fe01e412d820b0271381e6ea894c8d631be435846e78dd21b9a310c62100ed381647b8d3d11b91a8637c86a09c070e044e3466d83d625da332c2c70cda1992700c4870bb937fe4e383b9139d37f62de81e903ce005403f8d149a7b054469e4df98b7616f46fc4dfb8b7616f400f80211142230c6fcc0b9025a046a6fbc2af050137d61248df3878e15aa313c6270de618126f4c8f10a7a23f2393c0370e4d330666088509bcf0f4c2b54dd7878e02126e6c3bb076e375a6e5c1530581371e0e58920834f069c1268dd51b8e09242de8dca9b8f069c1268dd51ad709242b548b38172353a458c0791a5d1c8639088b11116048444748b18252048c4584721916623ac0938890834f069c6b582490e4e003c6a781bf0e411c9e026807d0ad51c862de87210b761c9c01b8dad11da03e438741a78b8e069c0078d4f038a37ac42a803d008204d4425884d02521c3a6cfc15701d5069e6b58249038a071c6f58883034e14ac2b34d91810215aa6c2c3ab0ad535ae2f58d851ad604ec2dd8d3d0bea06a46a285870afe27ac29e855f1b22339428e87b89b23245c09f88e09ad704ec6b5800f01d636426c2c5eb027636146c88d15002a003c0ce8dea9b23371c466813d119d36162f5813b0b7616f469e82c1010636140a4813d0936246a6c2c1c510a127ae09d890b027a04fc4788d3d11a917ae12685ea8c8f1bc432345eb8bea37541148de7012e36146cf89eb00ee18642f5860d1b2200740198037007235a46a28dc5037e224c499838b00ad37166f48dc5113136466b58d8493d736146ea8d910b7633941a081c713d536462f785f50b8a16ec2c3857f0a3a37cc6c88dcd07020df400982eb1aa20ea26e6cdc30ec136462e285bb00fa01340098033006e00e46b483a906fe37346c84df38bde15fc2c3851d0bea16ec052804d002600cc01b8d691b2237341e083809b3f16ec1d583b307720efc1de8d9f13ba37c60ad849a9b3f16ec672833b13cd36162fa8dd5038a17bc6f8885f1b0a37cc6cf853d10e9367e2dd85870afe0d8c6728ddd0a3a13f46cf4df38b76161c2bf853d10ea339428e8d909b0b16f40f68d690a7a21d46d08d711b0937c62de824103ce35a41008dea9bdf16ec4bf8ce512f9379e6ea85f51bce071442a4ded8b760df46e48383003e01526e6cdcd127137ae0df81c510b137a60fa81f11249379e11485bd1bce013403c807b013a029415e8d69112224641618d451b1a07c44854de7806e37960df89069bc7055c0784de18c7a377e37086069bbb16ec43a8ce510e537562fa85ef0b7a37540ab82c1010609044a480eb0b76005c1c08dda9bab17bc6ea88d31bba04fc4844dd5810e37526eec5ef0bea376411480770c3217ac31c89090b7a16ec15c82c302d21274248848712cd376e29e895e9bb316ec1dc83bd1baf257c672895a9bab024c046885d1a82225a6e9c5bb0866126c4b34dd184d2341c1404dcf8e0a19926e6c1ed03de35144bf4d7d812602346be8da11095372e04082c09b9316ec672837d11460e6c4ed4dc7827e05144754dc583de224a6e1c95f09fa27626e0c6f30c1d36fe2dd88ef11fa13f467288fa996b15cc2e08cb50db1180630085dc9b7b276c6db89ee9b7700f40344db98de619226dbc3cf1b39367e2de8d9e9b6b04f40918db380ee01546d8c6190de218326d7c03300d136b62e38033006a04da6d0c3c11b4136ae1dc83bd13b117ee34380770bf6188a6d4c61d00ed369e03b8da5864e18746d1c6e10d0536862dd8d429b3f075c3ef4d9d8b76126a6cdc4fd064d)) (q (ReplayFast.packedGroup 6 0x259c74983b9077a363e6c789e89d273a4c4c2813b010216ec03b861d0dc21a0c29e89e919ca0e044ee82dd1b353a4e03f85bd03d636fe0bb81c11281255e0d681571b7e255c749807f038a3a960e0892892af36fc15589571bdb23bc0e288f29b7f0efc73c82ab027602042dd8ded11de3a944788de900ee14f467283810c3a36fc47d82dd1d571b8434183269d4b0aac751ce57038223b26f6c1ad00fe16f44ab8ded121607ac00a80ee9bdb39e44ab81ad02ae37b4749c5d712a537b61df813b00ee1864378860d00fe16f46f681e71cca395c0f681c11d26224a6f6c5d712ed255e1df8e79027601dc30e86e10d061864378860d035a055c04085bb1d4633941be838107060b7475282eb07ae368475589571b36228c0918dec92af255c44b802502460152752c0810b7606b40ab83bf027601dc751838105ba339430e86e10d063a94755c9091b362452752c1ad0b7602040ab83bf027601dc751837d0706186437886950bae272425183d89d47175c750c53d138d39e603f80910126022404a891d121e224448c8e651b42242c707c53d122d06b60d6807f0b7a234c70788d503d605dc0e088d09c1f06b4040807f1c1e06b4469822b1172239473c8d7b027602042dd8ce50702237c16e84fd064e1a0c370861d00ee024446748b9835a056446981af02b206b446981c511b23aa415588cd02b623740e088d11cae235413e85bd0fbe16ec2c3857f11d2147429e8ce511c106b645c8271035939ee2dd83b9077a39ea0d6c1ad122606b445c807900fe07144888e67121d3a760ad89129d2f1be436d85729bab05cc13e8d5583da076a496c69507b122e60d68908913f16ec2de82af0f7d06b674b88b9035a227c6b98950913f22e474b81ad010201fc4a6856b1ba906b60ad8091055604ec04085bb113e24b431e863f0dc21b542f8861f1aaa07140d681ab11e6268c0598077001a0edc16e8e6a9aab024409d8081003e07140d689a300ee10cc1d883b71b92266a496c13b012205a444f815b038a121c4d148c383da22c244fc15b1ae626ec44f81c11259227e15588f5012204ec0408e57113e25d40b18d55045618fc03b86d507620edc1dd86131bda26ca45cc0e70556057474b809100fe230c47789531d42225c752811f024222e44588ea31d3a254c4a4822d03da04ec4a68ea912de37643284ea981023a9e03f856a9d4739941008ea29d4b3a8444b82ab11de024409d807f0b7a38bc13e894903d639940bb8ea39b8e2532750c2ab11de3a5c048813b00fe16f409181631c5e18fc13e86d51292184c0f381ed1d3f007c0294e9d8276020403f8e651b762524490822d04fa05c47178121117222c40f681db0ad619244b786f31bb22702717c0b31d3603f2461c2ab012204ec2e385c304e2230c08f81351c5e058c16b863d0dc2181c025807900fe008c712892e918709c433680e711853a5e07385bd05860ae474b82711c5e19b4461c8c31d3a007c01188a1125e36ec4574e9d855623dc05980e702ba024404085bb0b86012c30186f10bd2003416e83810922271c25c82e105ca270c19889c491870aac47b80b301ce057404880810b763a7402586030de217a400682dd070212444e3849d11853a7603c801d003e00944508e9d1385230e15588f7012204ec02586030c0e1bc437085e90c7a00340b282e11186270a336c07f0b7a05b40b9866c918701e409081231186228401d8e9d873e01aa717c0910276047c74e81650c7a1b843038e2e9d3b0aac2de82b901ce05742dd8e289c5f171c15581350b7a0ae4073815d090202440258023038a38bc7044e9b8b7618c4379863b1d3338a40b24e97858616f415c82ad12a53a4e00f8e929d2b13cc2b74e938246014a748c98b1cae251a747c56f135538be03f8e2f1282056c138892e9d0f08b4111898e9cff020403f83b5077227744fd83698a2215ba155c2ab02aa0da44b38e89128238f44c2808100fe16ec0e781b513f20064740838113f6396e29e89e885570da40a9813b00fe16ec2de8e871cb6254c4848dcd1bf239fc4a48dfd03d607b400a81770236248408f82ab0de6183c02988971cca072c4a642ab8c3618ec03b82ab02c539fe1b4808100fe39fc4af853d0ad625ba6fcc01f0042225c6fc88b89d1b00940254e7f86d239fc2dd8ce50866256a6e6c5bb1b993a1e040807f1d0e0efc2b58d2c9d1708d44c54e879d0e38f40a9813b010201fc2dd85bd036a005400c811b0702047c48b89c712fe024411680770c321bc431c82ad02c53a1e71e8e7f00fe3a1c29e8e89124a073c0dd89870a1610cc4be4e8980fe3482743ce871cfd34a603f8d289d0f01fc0da81bb02ea10cc4f089e5128e142c0e789fe93c314447408937039e278273fc36902aa054c69e813b11a6233c46e88e51c7a024473c88d5045a01dc30e86e10d063a1c470853d11d23a044738e7f03a22362743c08100fe16ec672838111be06f600c82dd037a13cc1934e8589e606da741c4a307b93a06040807f0a1215ba73fcd3d06d2234c71e88d5010201fc2dd8e0d1c4606ec4688019039e0e0447388e10a1214f44744e7d877e34b273dc91719ca24521b4c15502a6020403f85bb06d209c44e581c50382263c4978e5712ee15ac4e7853d138e33946bbc4331389355e03b8d5702d10da60a98d3d06d222be0e28e0886d3) (ReplayFast.packedGroup 6 0x22c607a80010276020403f85bb1ae2056c0ac88b11d7a3a6475f89e119ca0da4717cdff04fa3a6c7178e7a9d3723a41dc88e093c305640ad80f5000238f409d89151d36278275fce3d12fa0da46aa4ebd9d7a08b411789c506d2273a75ece3d12ee25f41b48e8a9d3322c46b8815902b603d40008e3d0276020403f85bb00ee186c379863113c233941b48e531d3203f40598d7b11d13a666b888b11ca618643788639027616ec13e8e989ca71864378863902b6000471e89771d7a242a4f0c8df12fa27140598e529163278475488b11cf739ec48e48b1800238f407a8d5500ea03e408f89a7010204840918ebf07660ee46e488c7114a36ec458893903da008c0b881db0c96181e370860700953afe1b68d2a9d731b842f84d559bde0ee44c549e19ae2056c0008e3d13c2355474ece8b1da535566b8815b13c2047c6aa8e029c1f383c48e4d5588e203d41fc8d550a6a14ec65a4d559a5614fc29b8cb4918b047c48a8121024623144518dbb1162355449b4e03800238f409d80770c321bc431c80f5134e01fc4bb897d13163afc6dd8925039e06ec285898693c3047c07a89a70002020403f856f06d2245409188a31b7627826b8c2ab000238f407a88c31ae2057474e85f50b76122c70189dc9d3b269c00082ab02ba35cc07a808100fe0da44d84e7f810201fc2dd856b1cfa277473f8eb49ae3000471e80f51186055c2dd8ea91ae22774744c9fb1c07339472d4d7191b611442eb8d2b8b7634aa46dc5bb138a272c6728451138d230e6f78451130903d615580011c7a04ec7548eb901ea24144788e89045e01da07ac5bb01ea16f43ec80f51c06230c09d88db1ae2056c74e8e2f11b935c67018eb91d5204ec6b88ecf00ed35c66b888db81ee236a07ac0f51c06230c75c8ea9000238f409d8ed100ee3b3c0ad8ed392ee08bc4e74ecf800238f4155815d1d9e17d2768c8c3027616ec30c86f10c7235c474cce991d3935c630c86f10c72380c4d382ab027616f40ae8d73122235c40b14e0391863aa40008e3d02ae25dc4e78ea1000238f475c813b11863aa44e78977045e01dc040807f0b7606f207ac0f511b7380c0ad88da9d9f08bc766c8d51d9310cc4c248db9c06055c4d38d7311b610cc4dd4e03823e230c75c8ea9134e000471e813b12ee273c489822f024601dc450861b1b761bcc49785ed1c05230e75c8ea9000238f409d8e8b00ee230c7444e279d92040c0598e269d9339b413e8ecc9d133ae47548001010201fc2dd8ec3037b06f41c048c3800238f475c813b1d523a2c03b86190de218e44618e8913163b3c4854e899186000471e8eb902763aa474580770c361bcc3248631134e01e403f827d01fa001c0ed81ed04bd39461c1837c9187230c0008e3d1d7204ec7548e8b00ee186c37986311ca209f408180091d91394608f80011c7a3ae409d8ea91d1601dc30c86f10c06269c4858123113236ec49289078046012a461c11f000238f475c813b1d523a2c03b861b0de619244d3824d01f23a244838ed10006008c72889251126230c0ed4ed1800238f475c813b1d523a2c70e4d5582e23552483c1231216241c0b881f303b53a2674480009d9f3af4766c5d713093b2e03c807f04bd3b260008e3d1d7204ec7548e8b00ee1874370868300fe3b12763c0770c3a1b8434182df1d8b0c9c27981ba9d87000471e82ab1d8337a44824ebd8556000471e88f102763af275fc0011c7a242c15588f10276226409185d7130a3af60ac88d51c5e0a940b14e8b845a3a2a0dec61d0dc21a0c0de4ebb80fe06d275ccea9064a000471e82ab02760ef41dd83af1b5624144c585f513f627d46d089cf02b222b413e891d11d2048c7174eb78946331a756ce9d12353a3e71483dc9d0335cc4dd4e459bbe1a624d3c001010201fc75689a7131e055c0ad85ef11b2268c1b48433132d269e756808100fe269c6ca8e44934f000471e8ead12e6020403f85bb134e265c672899b06d239ae29e89aa86df09f4004836f0205269e0008e3d1d5a25cc116813b00ee18743708683010216ec74089a71d1e0c9c16e82e51cd53a3e040807f09e613dc7474e8185563ab447980011c7a25cc13e813b0b8e171474089ab121e175c4d1815911b238bc08f8121024622f444e8e89042e22c2756c08100fe15ac756891d00023ab42f78e3d1d2604ec485853d1cf601dc30e86e10d0639ec04085bb0abe245c6728381122a0b741934eb599ca27a2701c0011c7a25dc04085bb004605c400682dd0a7a380a756c5c30b8e0004040807f0ad617bc16b8e3d0b7a3ab412987c703ae0abc4bb4ead800238f4040807f0ad617bc74985c30b8e0b5c155813b1d5a16f432887c70ac639b44e74ead858a00040e58eac9b5736ac4f283b513d93ace4e5815911b93ac630c80769d5f36844e34791858a09f43c84ead9d1224ba749ce87044e25da000c08100fe15ac0004e7984fa128c3e04d2d934e141c4cb495784fa1f520d6c5bb076e0eec4e38ce5138900060d68157000222e645c8233046a254a45cc96f0462273a000ce79035a055c45c807f0b7a255c4b7891d139e27ec000898b03d605dc0e0894680030aac482813b1a5a01dc30d86f30c9218c404080790b7609f40b981db03da34c407e8101000211444f68ce506fa27941c18db5115a36846b089f492af39e445c85bb12ae))) (q (q (ReplayFast.packedGroup 6 0xd9a07bc0770c361bcc2f686190de2183478880230382257c44b82e501ed3c4630d86f30bda1864378860d1272224c172801f01ef03dc0294f0d846a051c03b861d0dc21a0c00085bb12fe252478582bb12f93c2e00085bb09fa3b9c4c08f07878a126a777c0f5134e3bba781cdb71b553bbe4c58e3d12de3bbc748c98b1c7a25bc0e08e909dcb03ac4744e8193f227644be83ad1c06276a4fcc3b5075e25fc70189e693a7089c118894c934f16ec000894187a6126a07ac0f509163c0c785800b13963a047728f06801725040a3827d001525060448095134d002e4fd822f0b7633944ee83bd1e1a3c444d1855f00ee187437086830c361bcc324832703a2072c00582df13f225040ed89d302ea139402281ed03413c462dd8ce513f627741de822f00ee1864378861d0dc21a0c7868695000208e477c89ef1d8a16ec16e8f0f86fe0e0c1ed4f0d8002259c13880f111c93c2e24589851c7a259c78382371ac13c0e2458f030122246a732c2371cc93c0e07a848b13f627a478189cb1e163c22740c9671d0217ba772c0010b7a08ec77282bc9e1700042de8d749e0703d424589fb1e0638f47844f0381ea122c4fd8f031e1314f44c24f038916259c07a89fb0772051c11a80771e063c1e0e289a29e0b14e465a4f038c361bcc2f686190de2183424585bd046e39940f381eb115207b40b6801f06cf3bb4029836701ef03dc0064f0183e239447764eff9d0624224d8c9c5057a0b2c4d84efd85d63bee04f83a89df30f0477bc0a701093bd64a98ef3838a263a4e7c5f5139d3bc64b78eef838a26aa73dce3d1cf53bb600f80569dd7024448b4ee180fa09826bcc5d713d903d607a8ee11dd635e2770c0f51dd637cc07a8ee11dd708f412389a31dd307144b34ee19dc215aa773c3ad05ca0c9a770c0f513d227bc7708ee313953b9616589ba9dc700046a94ee181ea0f444ee82e5075a02540a38d61130a08b476fc0770c3a1b843418edd864e36fe27985669ac316f471e8dbe81eb358407a8247047a08840418451029216ec7618ce51b420e0416e8edb0aca13cc71783bb1b4d3b6e049808911393b5e4b98ed5838a2522761c247047a230a6b0c0f5048e08f4110808308a216ec4618ce506fa0e0c6b08ebd92c63abe0e2899e9ac33584717c95b11b707144cb48c393360aae0e2895e81eb15ac07a8451000216f41e682c1138d03d66f98d7901ea08b4717845102920aac6b889e7016602541d880770c32186c30e86f10de61b8434a86310c921a0c07e856b13ce0ec404a807d07a2276446d88c303b538be6f98e2e9d0b07c43c84e7f8b8e17142de81e703d602140bb8e7e9c5f0aac07a822d1af215ac22889e7012a05241d880770c3a1b84341861b0de6192431886190de21a54000807d07a2276446d81db118603f46afc0ab01d9236e0b6800b02e60c9c742895e9187047c2e281ed118601a4037803f0745230e4f383b1114a01446af40f588a2355472980f51bdd0aae15588c3049238bc4e548c3800216f471782c113950aae07c80fb1186236c1eb8ebd044208f41248243055625dc0d6898f0112007c0f88e6100a5236e46185bb0b8a3abc1e6837d07020e0c17583a9009e3af411082490556358446d4ebd9af23abe4618451000216f44e38e9b84920b02717c5bd04fa261471e82431b7f07ac6df89669af30f342b548c388a216f413e8d79118638f412181eb02ee394c7174e7f8142087a729c5bd048607ac00c85bb079a0e02717cd2912bd35e613e80f5877611442dd8d7907ae0f1c701897f121603d41be8091003e0e0c6da82210ad5380e1e38dc9848615aa6bcc451000216ec2e285bd1aaa0f341be83810706006417583a9009e35e46b080f51af7090c0f54d61812a35826bcc5bd0442089c04281eb013e25ca6aac5bd12fe38f412181eb12be05dc694c1c1127127864fd843311d1269e4548da113dd23164f688b18bae27a2155c9cb139222842288eae81eb261444c898108a236844bf400181ea02440448891012a24646d08917000238f44858ea90a7a247207ac0010556020403f85bb01ea22c447d8ce506d23b0a458c8b101ea000409d808100fe16ec73f815b02b23af475488c513c233944d38d290c621bcc30d8e2f00ed34a607f8101016609f446e49a780fe020400080f502b63af471e813b1aaa394c03b48c59d5239fc0ac815b116203d4000813b010216ec2de811f1c0623144d38ce51d3637fc059827d0206158c319891d1a561b8409183ad06ca17c445689f50f9635e469449a793ca24546d583b302463722462c11f1c063aa403f8081000203d473f815b1d7a056445889a7027601e42dd80770c361bcc31886491a6223146728d7b0166040c13e8ea0918b271413e88c49c073aa403f8081000203d473f815b1d7a38f46aa8e029cff000471e8e7f1d5201fc04080f51d7a17d411789a71da335cc4ba4e7f9d5200044d380f51cfe22c471e813b00ee3b446b985f51dae3b542dd8ce50a7a26ca76cc00500953b5e07a89b09dab000471e89749da3186c37986490c6204ec2dd8ed102023afc13e8ed3938a3b4c4e74ed1827601e42dd8ebf1a623b444e28ed399ca3a82768c5bb04fa23146728ecf8bae396a698c91d139e34c413e81ed0206001c0ed4ebf92ee3a664c28e7b8bae262a311c62300ed35c6472845111c1) (ReplayFast.packedGroup 6 0x228c00085bb11b6126a49bc2370109236e0a388a307a60f2c45c80770c321bc434a88db12be25bc7998eee91b7051c03b861b0de61a2c32486310afe0f4c2c383cf0a3a0f2c07a88db13b2274449b837091b7051c03b861b0de618c407a80010b7616f446d827d02061f5c05580b309fa3b9246dc14700ee187437086831d223c3427e8e571dce34a2451c0f50b76236c4518f391db2272c4a989c5029233944e38e631172273c03b861b0de61a2c6b08f3a9e7316ec1d883ad1b1d3b6645188db1cc622e46ea814700ee16ec6728ed91e723b3c4ab4f398b76339430d86f30d1603d474885d71e71228e46d80f50b76020c1d588a3139627140a48ce507a2271c45c89cf00ee186430d86f10de618343458f3b000a3cf47a0c53d12ed3cfe1c38cb49e7b16f473281e7114207b41c480569e7714f41b88977071239944504d618b7633944e382e11386072419989cc91470eac46d80f5028e228c45c80771ac2375279cc9e9130a0dc4732838911513cc630d86f30c62051c6958e9106de3cc279bc9671e6b175c4b74d618b76339476c8f310bae020c6b04f318c361bcc3458631028e0eac03e80f51a563a441b8827d07060e141c4810113ae22b4784c11f1dbb00fc0354d619ac23c244f44ed98c321bc43018ed89bab27742eb89e49147051c1d580830b7a0f341e889d912b608c403b86190c361bc4379860d0c62192434589d106e200141b7897d1cca079c45181ed00ad2746118807d07060e141c489d11146399401f897d1baa01b249bc14706de25f40e08e57126d236e1d788db1cc622e476e89cb02923cc276ec8db1cc622e41d781471dba01da799c53d07123bfe4a48e65112d3b76731861d0dc21a0c30c86f10d2a180c4ab83af1db20c9c27e8eff12cd255e1eb85c3096e03d42dd85bd13f6247474884a312ad236e1d788db1396254c0a48edd11723cc603b86190de21a5424383dc9dbb020c1d780f5079a271c1728edd1b7e3b9a76ec6810d061bcc370868b0c3a0dc403b83890456389e4508e6512ed236e1d7800111b622e4078814700ee186c3798631010603d40798e271ac2395c21988d10382234a46dc14701060ebc00085bd11b601dc116823112ce252421981eb11a6355600a80ec91b70f3404183af0c36187437986e10c621a0c76e80f7828e03d400482e5020609f46aa40f5800203d446d80f7010e024404980951226243c11d89191e170f140424ed19ad6273a07bc0f50b76000407b849a9d1f16f409e82c11225370e04f8f2e936316ec1c040f791b603d41e783d301ee27144d889970bde26ce0e2895a9363000404185bd11b603d41e789b101ef236c07a83d3078a03dc4e489b3133e17bc4f5c1c512c526ce00080830b7a236c07a83c501ee272415e82cb136d03de46d80f507a6273c1e580f7136627ac2f78ea093d703d41e989b311b6273c07b83cb0a7a230a4d9c8db01ea0f2c4f589c71ae626ca4f5c8db01ea0f4c4e7853d01ed03ee30c86f10d2a16ec74740f781ea0f4c46d80f701f638f42f7897681f703d41e980f711b6273c1e583cf0756161c2bf851d1dae0d9c07d855f0f9b16f43ef436786ce03e61148233129903de46d80f71c7a3b444bb40f791b603d41e989cf07960f3c1e283ab0b0e15fc28e80f90f9a183c07b8e65129208cc78589eb0bf503de07b813d1121183e2e2804f07120e9430747cd8b7a370a307c5bd0abe1f3207cc8db01ea0eac04180010b7a03ec07c8f310c1e03dc7328977057a0b2c4ba40f791b603d41e989cf07960eac44c80f7112d3cc646d80f507a6273c1e583ab12fe257c07bc23301ed183e00f838900aa183c37986971ddd3c6e6db89149c1f0f141e789da91b7236c0488089012a2244049890f1e563c6c7078da112313cbe11c80849e3703d41e58f1a9c1f398c7074f2d93ce14f44fa4f2b921639944484f25914e39944c04f1b91b60254044809301ea0f1478c89e7133e229c732853d13013c562dd83cb0002125c1be8e6307ce3af246dc5bb01ea00046b188da9df716ec1c082eb06fa171411c8ef91df6021246dc0f5000216ec46d83ab09350da612383689d870c941da83af1b56279c7618df291b7236c07a80010b763c9478d853d1e293ca611c856a9a5b07140e48d2c9e4f0f3c1e989e49e4b03d400085bb0936236c116814700ee3c6c29e861d0dc21a0c30c86f10d2a03d424083c513ce157c19383db05ce32e278fc07d0106097a6e1cdc30fbd3c6e07a8f1f1e3627b4791c3d31e43091c2b54f1f9e3e3c6c4614f1f81ea3c6c4f68f1d87a6398a78dc8db045a051c03b86190de21a5407a8f1b06d63bba78dc0010b76126c78cc3c507a627d2777c5bb1c520f6246dc0f51dde236a781c5bb0796000424b837d06c637bc1d783e713013bbe2dd80011ac5236e07a8001134e3c0c7778235028e03d403b86190de21a5446d8eaf9c7a16ec7578f1780023672757c3c51d1e260246dceef046a051c07a8f0d01ee3abc46d4f158576276246dc0f511b63c4e00085bb0576256a46dc0010b760aec46d4eaf846a051c1b3c8c3000216ec1b3894d1d5e3c46041849a9d5f16f40f581771b8d0d9e03b861d0dc21a0c00085bb09fa3b9c24d83c51d5d03de03b80f5000216f411b8e571cca079c0f581ed02da03dc6db89d90c361bcc2f686190de2183449b88a30046)) (q (ReplayFast.packedGroup 6 0x396408180ab0166354a07bc00b01f603dc4e9822512a503de07d806f00ee3b5472982431d2a03da07dc00b131e25cc729824312ad01be00580fb1c7a01bc2f781bd028e3bbc4e7897707963a820dec00b01f638f403785ef1d3a01dc30c861d0de21b8434a8683037a1f6413e89cf07ba0f6c29d85350abe11d419382e719691f6607a85bb0b7a1f620dec9771316175c2af89851dce0f2c4bf406f810600042de83d31ac2020c00085bd05820f34041800b037a0f3407d8e3d0106002c4bb8973044e01ba07dc32501ea161c2bf8d310a3a03ec0a389cf06cf16ec2af883681f7020c00085bd0582002c69880f906ce075403b80f51c1e396c0e280fb12cd396e192857f0b0e14742dd85bd129a39644d584fd0fad383e0058e0f038a3cd44a94e0f931e175c4d540f9917203e469b43678016020c2de83d71a623b5c0f58019064a01dc30c86f10d2a383c72d83d506ce3a3e0e2896e9cb716ec7874e0f9d4a2532698c083000216f41e98d311ac30b047774d31810600042de82c11a61354e07688d89a630f34041800b1dea255e00589d300dd06f6743806f9a6201da005c00100de38f411c800b075606f44ab856b1cfa000474489d79b6e3ad24abc1bd075608e419283b5118a3be47318daa918b3bec4f341bd87560ebc1d983ad1a560da477d89d8801701bc11c800112ae01bc11c80010b7a0b0400581bd00de08e471e800113ae15ac6a988c51e51354e77b89c893af383c4eb8d531ac2175c7444d6193920f0c4e24d5393ae27d41e189e493af0f1c1e889da801701bc11c80010b7a0b040de806f047238f4000800b0ad6275c72d806f047206f4005856b000223162eb8085014e27d2005c1bd00de38f44628d291d3a01dc00589c9078a272a005c1bd1a5201bc71e8eaf00160f141e58f190a7a279a694c3d3078e27ba462c1bd00de08e471e80f5000234a474e88c513af25dc4e489cf1df23a82462c0770c361bcc34586490c6212040de806f047203d42dd8d5304fa3b1c08181010bae275c0048007016a27d424a81db118a153c29f8d6106e1354e2eb8e909a530f341e389e713922604172822d04fa01dc30d85370a7e1bcc318868b020634a408041bd80de08e400081bd12af051c74742b189363bba0dec1bd00de000411c8d52837b0ac403781bd12ae3c84794ce3d000216ec75bc49b1d1316ec4ee8e891309255e03781bd1c7a16ec79489571da506f6158806f1c7a00040de8eb71cb625dc4e7853d1df6271a72dc06f1c7a00042dd849b001727ec4c2800b1cb506f6158806f047238f42dd8f291d3a01dc4ab8977139e14f40de89c692af12042eb89569e530ac475bcf2900dd39ee24081d91d6d0ac60378239000216f416082b09aab16ec2de84870fa90ac66aa82b1028e3bbc1e789c4856335540378e3d056216ec73d8ed39da625da73dc06f1c7a0ac474e80771aaa03d42dd85bd1e62175c73d8ec584fa1f6273dc985079e25f26aac06f000239ec0a381451aaa237273dc06f1c7a0ac474e80f500ee39ec30d86f30d163b144e589cf0796271c1728f3a9d8b01bc71e82b11d3a01dc30e86e10d06186c37986311cf608e407a8eaf04fa040c0048ec49d5f38f44c286190de21a547574e7b856201bc0008e7b1aaa3c3621988dc9cf701dc30d86f30c620f5c192848107aa01bc11c80f50b7639ec13e8ec70202040c2eb89d7023e02ac05782eb11960dfc021830f01b939ee73d806e9aab355471142b180de38f407a83d3079a0f4477782b1138a25f44ec827d045a01dc29b853f0c361bcc318868b0202040c1b78d299a520dc2777c1470292272a0ecc3d70b86128c25b81d885630f341e9806f1c7a0ac47778077122608b448542b187ae01bc71e80f50b8612dc777807703b2128c4e5822d130907662dd85bd0faa076415889769ddf01bc11c8d319b7e03de30e86e10d06186c37986311dce0c9c07b89c69223128c41848db800208ec2de82bd05962442037c06f1147000411d8d5280df228c03789c9014e03d400085bb1a62398c4e788db138a33944e38085046e3d026b0c47d1969236e4e789530b76161c2bf832511b534c6451806f1392254c07a85bb0b0e15fc1e183c7138a14746b089ce80df00042dd806f0756126c6984eb58b760eac00084971b56276c6eac3e706f934c62dd8d311cfa27ec1de83b91d6a3752698c3ab1cc501be03788a31e2e03d42dd85870afe0f141e783d31e32383c4b188db8a3a3582037c8db1cc63cdc0a388a311b6398c45c80770b7634c41928ce500de3b3c00085d713de2614772c0a7126d01be0a380770c361bcc34586490c6203d44fa8e911a56029c13e817306de0dc408081db0706014408f81ed00de22b2698c8b9114603d42dd85870afe14746ea8d311ac313f441b4d318c361bcc3248631028e03d44fa8e91014e09f4698810091b7228c46d88b91ac237541e18ed993de175c4fa4d618b0e15fc192851d1e6e03d42dd85bd1ac213f415787d69ac3051c03b861b0de61a2c31880f513ea3a441e088c504fa0dbc080810306e214dc29f8d2988fa02d465a48db914600041e383d113de276c21980f111c5228e45188db07563c5a46dc8db12a6228c00085bb093603d41e783d3079627144e789c709fa0b947738f3b0d022746379868a91b7236c1d583af07660eb47318d2a91b7) (ReplayFast.packedGroup 6 0xf2c46449d7800e3a8a4bec00712532414464c5d71201228600380010b8e16ec2de823d119208f42b58e11000e25f449488a092fb001c1e888fb1a7a237c4eb827112b524a600383d3079a25f44948e3d000e0f4c07d83ab1c2227ac11e80010b7616f46948d3d023a00540db84f3001608b47664d29925238f400383d301f60eac70889eb047a23c411680f49253001c1e68929000e0f4c07d83ab047a00042dd85bd1a52047400a81eb1a6208b411889489a6338444f5823d01e934a600383d301f60eac70889eb047a23bc11880f4919323dc68f811d017223240038e0507a60f446bb89ca93f3347c08e80b91193232404249eb8122025448c49d7800e00042dd85bd11f6269e08e8987802a388a4bec8fd13d234f421988e0925323f44af8d3d11b709c447048c9813e04e2462c67f0c0506f600380010b7616f447b81bd12ed228647f8d291a7a10cc47147ab800e00042dd85bd11f625f40decd99023903ee0a5814f11ca34f448040f59b7e002e2fd8ee6800f000407a8007010e024c04a800b01f63b6c4cf8da11dd606b42fa87ab1252265a0d6c2491bad03ee00580070122236a037cea1139d002e07d800101ea001c0498089012a002c03781ad1142273c6d08ea0835b383c07dc00701260244487800701120244795406f8b76161c2bf85bd133e27244fa8f2504fa175c4f7853d0abe279c3eb8ce50796231428e400b80160f1c73180070126000404a80fb1c1e263a005c007012a0224049899f1392383c79240078016001c03781ad0bea17bc0f781c51bb106b60378007075635aa037c007001603d42e385bb0b8616f40de81ad03de01bc13e856305ae24743ecc2c50f7d01be00381ad1cfa01bc2dd8dff139e272c67283bd1d6906b600381ad048e36120d6c007075600042dd87d9035a126c4e547d991921f640de800b01ea00042e385bb0b8616f413e898705ae1efc1628f1a930f261c77487d8930f001c3ec81c51b99232646487d9037a001c1d580010b760ed41dd89871396271c6ea8496930f001c1dd83b500de002c07a827d130e3c54761498783aa171c2dd85c50b7a27a46d0821b115207c43c948c9800e01bc00085bb1192276c67289e7076e36f2464c00707563c8403783b50776279c78a89ee8fb3001c1d58f210016001c00088c9132e02d41db87d8913f0ab444f48c9800e01bc00583b50776266c78a89a2837b001c037800b000206f473e81ef0a760ef41dc89d7114f16ec6c7453b931638f474741ef9b2a26aa0dec007037a07bc6f783b7134e26120f7c3bb13f23c0c4c241bd8756372207dc99f12e6090c73f4007801603ec00381bd0bde14ea0dec00704923b8a003c1ef000e01bc17380fb001606f471e8e9300ee1864378860d0b76229c4e489cf0a7a271c6d083c11e022282453ce0f03df06f471e8977001603d42e385c3055a0b5c44f400780de0b9c07d800b037a38f474980770c361bcc3248631048e261c00389c9078e15bc28481d11399001e123806f01ea09f40818101000e02bc08f81db03da07c40f78df31192229c49d8f21008201f40344987848e38f44c083c70ade14240e889868563376c4b741bd81f606f469882b113d625bc7898d609a630ac42bf8587064a147407a836700163bc24f5c1c501f50ac615882e7828e04f448942b185ce03ec1588e031da90ac607d806f13d503ee037800b01ea00044cf80fb056226ac3d58997016a24a61e189290a7a25ca494c2411cfd1eae2f7894d1356171c2dd85870afe17142de832509fa14743eb81c11252075429e81d713361eac6d0821a925325cc1208928856303ec151806f0016267c2ae83c71da103ee00580fb00de267c69883c51e2d03ee005898f028e01bc4cf8e0301f625ca037c06f075e0ecc1d68f39134e34aa05ac5bb1b2501be00580b5056217bc037853b838a381a037c06f001602d415885ef1a6e14ec71747d99b6e268a29dc0010b7a14ec6ba89728a7716ec6728d82856302d403780010b760ac429d8e3d1ca21f642eb8eb68fb302d429d8e3d00de394407987d88a7714ec0de853b00de354c2eb81c51e26259a6a9c0b51d1e14ea158c0b500de0ac471e8d531ca316ec7694d539c7a02d403780f501e639441e78d529ca316ec2de8ec512f90ac629d81bd01ea01bc05a82b1079e071479b4d618bae259a6a9ce890bae1f6673687d88563161c2bf82b113c914ee00580b500de263c4cb89ab1aa63c5c29d4d5380160f3c29d40b5800216f474d806f001603d46a98d611c7a3c8474983d3079a0f4477789d9138a25f403b827d0c361bcc29b853f0c621a2c1b7810306e202d479f4d6180de354c6b0800b1ca203dc4a94e519c1e01bc6a98d610ad6090c76a4d6187a226ca6a9c00b132e0f441b4894d01ef34b42b2406f801603d42c3857f064a03dc03785ef1a6e0ac628e836680df01bc00085bb056203dc6a98e3d1d3a01bc2dd80770c321bc434a8d61139e25dc29e83db1ca2271a6b0c0f71aa638f474e80770c321bc434a806f00023584707c27d0fb135862dd898b07ba175c24e84971309354e07b806f01ea0c942bf85870a3a00042dd849b06ce000407889e09a63263c4abc9ab0a77175c4d140f780de35ac0378f21000216ec15880f705cf03ec3ec827d037b07144a940fb80163a1c03b861b0de618c40ea80f50002)))) (q (q (q (ReplayFast.packedGroup 6 0x272a457cf1d1c2209f42e184b7115e35c4453827112bd22be6aa88e4914f11446b8827112cd228e000885d109e09c443547d791aa25da347c9fb0b861a3a155c53d0afe161c28e85c313ca27ec22882ab06a61a3e25b89f50b7616f413e85d70faa128c48e462b8a7a27ea29dc53d139d0aae2dd85bd04fa175c3eb896f09f627fa0dec9c90132244a07ac00110aa026443c40b588a226ea005c23d04c1001e36a862a8003001c00580011afd002e00580010b7616f405a811d002e0e0404180f48017001c00085bd1ade002c00380f5048209243d585f51dae14f415540f58b7a00041608006816b03d4005c8a3000f001c00085bb0b7a06f400588f71c0a34f408e89eb002a005c05a89c719ca0e041bf89c501060eac1e683c107960e0c0f58e9d1396053445740b5800e002c47b85bb0b7a000408e8015016a254c71e89770a7a327c4e740f787560ed41b489c4816b06f4779800b837a001c00085bb001602d471e89a7056203dc2dd8ce506c6001c00085bd0a7634ac47d811d002e0e041e588a68a7716ec00085bd0d1e14ec08e89eb002e0e041bf83ab07820f2c1c188af80ee1864378869507b6238c21989ee8a77001c00085bb119a14ec219849b12011a3e0008d3d0a7626c400b80ec8a77001c464890485630f3479040f79ac603ea05ac1bd0b76002c672836301ee26cc05a40f7837a002c07b85bb000216f407a8d3d023a005c1c082b10782238c138896281ef001c00083cd1362005c68a8dec8017002c07b8e3d13b234f46b0800b01ee38f44ec85bb0b7a000408e80b9037a27ac745853b118e00843478077075639f424d89e88a77002c07b8e3d13b216ec2de8001023a02e40de89eb1d1614ec03b83ab076e0ee469a453b9c7a186437886030a7614f445d453b8c321bc430188a1119503de07b81bd000e00042dd80f51a7a14ec0a580fb0576237a29dc1bd01ee14ec15580b48a77002c45c81bd01ea22bc0ea88e103de0ee429d48e19bfa07b40008d1f023e27ac69e80770c321bc430688e1038a37e402988970402371a470c8d904e22532457cd3112f903de00581bd01ee38f44ec8d3d13d61eac6b089d90b7616f4000811d01723a2c1928dab115e35d42dd800109363a2c03b86190de218e430185bb0b7a000408e80b91a3e047c1e289290a7a2474461c2c502c522be4ec8d3d115e22f4764853d13c122f669488e8915f238421989e88f57266c735897281ef002c0de80f51a7a16ec2de8001023a005407b89e7037a03d469e88ae81ef16f404189d68017002c79081bd00161eac07b80010b7616f408e8017117a25344ad832d0a0e07444b548bd837a002c3d580f7000216ec2de811d002e07140de89971a5a0cb207bc00701ee23ba3d5c00b1e42002c3d589f3037a27ac2b58243117a230a4f9c007000216ec24d80fa93d70244049890e917b0b941da89d3000234f403b861b0de617b476b88bd13cf374c46948bd8b7616f4000811d017202ac0b9800d0042071445e47ab80163c840de80f5800e37b2005c1bd000216ec2de808307a21eac08e80150016265c0e281b512b5002e0de85bd010616ec00087ab023a00540f589a70172001c1e980fb078e03d40db84f30a12002a4d3ce871d2625ca005c00b13e607444cf492993d622ee45d88a18042012a07ac1bd078e3af446183ab037a274c00383d301f60f1c4f5808301e91eae00383d301f60f1c4f583d10756020c47988fd11fe23ec11380f4837b001c00085bb0b7a22843d588f71c0a273c08e8dfb002e06f4117853d138e0e041d583c1079627ac4e5814d1c3906f63d581bd046e25da3d5c8a1000216ec2e287ab125238f411c89f913ce27641eb837d07023bf479749298f56001c00085bb0b7a24a44d38ce5070223ec00b811c934f24a445087ab000216ec4d389f9093608dc4be8d31114f175c4534d319a7a14f446a497d9a7a3612494c7ab000216ec24d88a10f56001c00085bb12fa0e0400b8d15125125f645087ab000225f44fc82371d323b3c69e89e093f3171c2dd85bd13f127660038ec08f571eac4ec8083114238f469889e7800e000447f89051df237a24ecc7ab13b2020c00380010b7616f41e28f19079623fc4f3811d0a7a00540f5898093b322843d580830002276477c8ed893b3228404180010b7616f44d38d3d023a00544ebc1eb1b1d269e003890511de3a8c6f447ab9142001c00085bb0b7a275c3d580fb13b238f474589a71aed276600389d70f5603ec45088b91b251eae04180011e4e36dc1e587ab0a7a27626c9c083000216ec2de8d771a7a047400a81eb1b1e33944ad827111bd363e46a8d850a7a354a6c2c8e91b0709c44b748d5929209c446a4d77812a0eac04180070b7616f447d890519ca37a447e8e571cca079c476888f03da01dc01183891b62015a005c0950756002c6bac8c7004238724ebc8a113ae0ac4698c5bb0b7a00044d342b18b7a020c2dd8001023a00540f58d3d1a620f2c1588d61829623a44708d298a7a2352158ce8b1ac234a415884fd04e223a26b0c0950756002c6a9c8db12bd34c619285bd010616ec000811d002a07ac7458017012a0f5c1d5800701f60f541bf83831a1f01dc687861891cb259c13888e49a53262c27e894893af001c48289d71c7a34a2217c42f1969275e003890511de275c694cde91193) (ReplayFast.packedGroup 6 0x79c1008de48fc7274c2dd82c50fc6126c4b785870afe0f3c28e8d868fc70b140a385bb0fc6225e24d85bd01060f140f381ed040236340df893a8fc716ec3f1849a9123127404e803302ce047c1f3806a8fc716f404181e704021f660df89468ee701bc02887730556237a3b9c5c30b8e0b5c09a8773123a175c48d47738b760b143ec85d71152048c45787728fb316ec4fd88ad08a2048c3b947cb93a6051c2dd894d03de26ac2eb89a309360f141e7899f132e1f2c17284fd1b491d962dd8f110c93171c2e285bd1ace079a125c5c30b8e01bc16b80510b0e15fc12587ab0fb2223c324809d010a0f3c28e876504fa16f429e891d058a1f1a3b2c98b12160b146c3464980de01442e185c705ae1eac2e285bd043604d43b287e30fb216ec783806f00a2170c2e382d70f5604d43b2817313a6051c32486f30c361f2c796464984fa192429e81db03e222b23b2c5c70b8a086c4e985bb1316242c44c82c502460db43b9876508d6114c2a78f04911f000444380eb8a7a217a028c0510b7a090c0f5817700de03ac4af899b037e24e2075c06f00a2090c6c885c50b8e090c2de81e703d605dc10f8015000203ac1e98085013a223443140eb8b86171c16b80eb114e227a446c0011bd621723f5c0010b76170c2de8863121e268c04e8451010a0f1c25b899f09461fac15487d480a33aa402847e392123a1444b405180de01444bf827d1336171c2dd85c305ae245c16289410b7616f43df848b13d1014602883c70b76126c3ec436d828e16ec4b988991216048c04682c502ce1dcc31f836d1c2d187e30f80768fb3170c2e3806f05ae1e1415587938b8e17142de821b026a1f6413e87e30f26114448d8e8511511e4e2dd85bd0f7e1e4c16281f111211f8e2dd85bd121e22744d1812308a21dc23ecc5bb12e62264485898502460b1422887728f0b00042dd85bd10be218c42a8cc104fa1f62028c051129209f4037894d0b8e16ec2e185bd05ae242416287bf08a225044b342ab80663542028c06f0556274c2e385bb0b860b5c0288941013a051c307827d02e61f5c30d86f30c6219240ed81ed1b5e1e1408f810101fa02cc6b847d78f96267c48c89ef012e39da3e5c3ad00ee026c04c890e8f0b02742e38daf1a9a04ca307c5c3096e16ec4b9890b130a2604162845109461faa028c5c30b8e01bc16b85bb0b8a0e9409a89410b8e171410d85bb0b8616f425b860f04fa1f5c22887710f961f543df879300a20584448460f8b8612dc4b98899121626144c08389058a128c3f142ab8002217c13e85bb128219b2037c5bd00de01fc09d82ab11ee23f447782311d523b044828e571cca079c1dc88ed111e07b4014860f1146022c475460f800221441c5838911f20d1c47f42ab80020aac307886b12a61e144bb8e57125e0d040e189cc8f0b183c4e388c90a75183e307895f119e236a307c2ab119e183c19d88c68c1f16f4037807f0f0a079c0f685c71cca04d472b81d50afe233c46482ab027615dc2c385c30b8a232c1d283410a2a13ac19f85b111620abc446827112c6183c77f48b193ea22b44ff838919c11e1603788cf11920aac463833b0f0a22c429e8d84919f01bc0ac88c90556233c46f468f88a2175c34748cf810201e42c3857f009a004c1a0851506592326754806e916301e40008d4110bd1e162e385c50b7a0e9409a88d504fa2234138896312121e1444b488d8b7a233c471878511191f5e2de88a9123627bc3c2c12307121dba336c5c3096e00042dd85bd198221fc43c885509461f52155c06f027602047318dab11720aac4e38953139e271433682e50f0a2374059853d12ee389c72b892f005200342f686f30c3601dc219808b1d591e164a980811cc6273c4e284fd0afe161c28e85c70b76039c759891308a214f44bb8e271cca048c09a8784855701bc155895f11b6020473188b113d90aae3eb806f0102398c03f85bd0556361446481d51cae079c0f581ed02da23444ad88d312123bfc49082e50166048c014808b001a238402948d1800209c442788d106a6070c47348c9919214f44a447d780de020473187d7119b257c4f688db1163056445847d780de020473182ab0fae013c7328d85119214f477f47d78afe161c28e8d851252258c4808896855701bc0408e6300fe16f40ac88df0556233475f406f80de00044b5885080df01bc000896b10d501be3eb85bd00de08dc0f381ed1cca395c0a388e912fa25ac00088cb10e925f605383c3010925ae03785bd046e233646681ea9197000444383b9119524a613888e3111a2406157860e91d316f4037823703d6395c73281e703da1f5c0a388cd1b56000443a88cb11be23960538f0a919b028c46648df8002221c2eb887e8faf01bc46f83d100fa16f411b81eb00021f5c466886a91bf08dc2b547d78fae384403782370b7a079c0f68e651cae075474088df1cc601f42de8237119a07aa470ceb90c21237e00088cb10e92336008804c9197000442e887910b2212c11880290712023c451ce6100ad1f5e3eb88f71e3a03ea3ebcf1d1ddd01be3eb88a300de03c46a987d7114603c4464853d12dd232613888bc918f000442e8271109d1f5e07887d6915f114c22785338a7214cc65a48a381e2228c47b88ef04e22332451c0f10fae22bc1e8823d114622ee0518084915f3c7445789c51e1a)) (q (ReplayFast.packedGroup 6 0x1b0434946cf8dae1b4a366c6d70d991b1e36b86c68bf31c142fc469d8e0a1b3a335c66b0d3919f6335867c8c7f1b5431f45ed8de617b233cc6f30cf1170638085c08df71bfc2e046f78dee170236fc6fd0b811b6637d85c08ae71b7c2b945f98db215ca006c5f9001917ce2f9800c8be317c400645ed8bda00322f4c5e90019186e09e861a8f27166c68945b98b2a16e23c8c595199913ae2cb84ea852316f414845b18b2a16c2210c599084111962dd846488cf16ec23344698b7611a2231c5bb08c513a62cb84e889e3165c27844ed8b2e13b2277c59709dd109e2cc842688471664211441f8b32107a212c599084916ce2ca85b28b6f16542db45b58b2a16d2149c5bd05250a3e2de828e816b0d8c05a40fb828e03ea000c0011bb91e1600088868ee7000443f4771800221f23b2c00110f11c9e00088748e07000443946f5800221ba36dc00110c51ade000885e8d23000442e468f80022162345c00110a91a0e000884e8cdb000442646678002212a327c00110a11926000886a8c5f0004441461d8aaa175230dc0af024203f2307c6590adf1b5c32745638ab2085a29fc07b0ad90db62ac83a286cf00ec06d42d9844e0952169c2d90b9a0b4a05ac0511aca014411d85bd0582020429f8d450ad604ec0ab815b1cae39940f6836d0ac617d405a836686db00041b6884e816b014411d85bd0582056c6b980b48ac7161c2bf85150682147229fc0511ae608ec2de82c1010225d429e856b1a6d02d605a88f48a6f19ac348436d8002214442a8cc110b2212c05980290246022c02980ff0c1a01be378862e80a30144037836d085d0e1e04681f50052014a037c5c30b8e01bc16b827486db0e1c1b785c7009a354403c836c870f02e470a8d1480df0144037838683b3087404f826080df01440378e23002a34540ec801106d301e402641d980de38f4028800110ea217c0ec853d110d07660008855028208e471e85bb0b7a0da470881d909e615bc0db8081002a047223fc5bd1c7d10be000886680df0144037838780020e1c435406f80a201bc1c3cce706df00d42e385bb0b7a386a1b6c1391a3d06860c98cb080df34f4463405180a238f40378ec10342091c00088510e4e23cc12388ed0ace07342848902834301bc47e80511c7a3b041b488fb05ca0ed412388f711e208b470888ff11d6050404c8ede81ef006419140eb847201de284856680df014471e806f01d6271c4bb853b048e37cc07b8913027a263c04b8e3d134e0da44e280770c361bcc34582e512ee272479083d3139611441b885370a7e0e1c21740eb8b86171c03782d700a238f42de80eb1336245c4bf82c50ec903ae028806f0b86171c16b80eb06de183c1b6827d08fe0684075827d08fe029471e85c70aee16ec2c385c5068e0d4c27485630c32085c03683e7092118660ba81a28ac709f42b187ab0a7a0b1448e41a18b8e38f42e2821b0aee161c1a3835309d2068429e85c70b8a086c2de89ab123a37143c841a182ea06821b6c5c30b8e0b5c71e89a7131638f44b9890b058a175c4c280970772051c2dd80770c321bc431c836d112212421b6c5d7130a171c2dd81351c520db2307c05100de170c2e382d701d638f41b7861d04fa11fc307804d0b7618c603c807d093518762dd89731316242c16288af0fdd183e307868f04fa268c48d82c50ac50dbe02882471be60dba23fc5bb0b8a16f401a80331b5a00e439083a70ee20dac3b7436f80a2091c03785c30b8e0b5c0a38e3d134e3c8404083d30f26183c3f587d70c36187437986e10c621a0c1b785671c7a0da40a384f30c920c9c4ee89db122a114404d8e7a81d738f43c28f23111d01be037800110ea11fc028406f80de014423f8001110e000471e80ea80df01bc02882391bcd19261da83ad13b50766000885f01ea21e4439822d037b0eb41728da680df014471e8eef00de271c4bb89cb08a214ec4e583b7000221ac05189131c7a38441b489c9037a27140ec82e500ee186c379868b06e20e144e1853380720132037c05100de11fc46f406f80a238f4708847f00dd0da61e8836888ff171c09280a3047238f42e2825f1a820872092c03719cd01be000885f04fa19b2028c05100de23dc47985c70b860b5c47582c50a6623da028c05100de271c092847f131e254c4e785bd1e8219240f581771c15192603f80831b3911fe4e3800110d6272c228847f06a6273c2c3857f0a2a0d9a23fc9cb122616ec2e189c9096e2442092c95308fe0492315c2430add11fe1e98ea71b390496092800110d6263c0e3835313990496489813d131e025c11289cb076e01dc30c86f10d6e11442ae85c30b7616f44e484b709461f542ed87030e0e1c1437c86f50cce1b6c13f85370a7e17042b98125070e0fcc23f45338b7a114e15787c68497114c2278cb480a3014412588cd049601fc2e185c700de0b5c02885bd0c5605643b981e70c92080444f844f08a61efc29987d912dd1efe704894c8ee722f46c1853d04e22522315c06f00a21dcc4ab45638b7616f43df84510c55092e037805113a6051c2dd824b12be266c4f68917058a1f2c6bc89e9112e266c48b80970b76229432481230106125c2b1849d1ab11f2e4cd8917058a170c2e382d70b7a25fc3b2c27d0f8d092e2e185c700de0b5c02885bb04961f2c3b987650fc6242424d85bd0106) (ReplayFast.packedGroup 6 0x1b92322c26f035e196432281d289b712fc2a584da94eb13242754a6794ea299a28dc65504dd145e28d85810a2d28d609f8b5c942b156403383a8940b0b941b84a039406285450081231425280e5018a05024e28d2501c1290242280a6dac02500960bfc33c86049b63155c2ea4b33885a2cca462c2df11892e765ce81cb17b11f8e3f1826894e306fc0e08a709a8335041344c7f8cf20bf263ec59b181714b42d84bf998fa30245fc84f7181531f66d88c7d09f231fa6d8c4fb09fa32426d7cc4909fa318a386c2ad0bba0b1c339870c94eb06fc53a49c78542271a5cfc65504d5290e52081c714852c4e0e481d116dd286e5898a1b03922c22528cb9f039229426d6c1c503822e9a54ac1c1152936ae0e28c129b4b16342c881869b3b0a641484d99883e03826cacb7b038a2dd26c9c1ff04bd14fe03e853e9b230bac1bc4181830206d26c7c29b0ba93636228810293db088c4f64d8788c2330a6c2c043064610741af4d83864201042774d7f8e3203443a44b0196022c0c2168aec9af316f414b85d499b3179466c43a186ba0e841b04d77888e198a6bac4bf09b1137e2fa82490acd10362b8840d09bd35c62e98135026600ec0364d59899235626b7c46b090a11526b3c2a10ab2019c10d4d65860e0c6400d4d6397a62f9c29e8bf09ac3166c6aec5e30b65356e065826c9ab314ac2744ce1898632d24f4c473055e3382255c9e9095535561f384b89aa71a942094af395f22bcc0918aaa9aa3110c20f4d418d8e196269bcaf502462a8a653c2af194d195e32b82689a6b1b9432a82689a6312fc26d4d2d86d61152695c3f5082934a6070813695d72ba454e812315d5347e23a86d89a3309ac353c65d0d4d140e281859299f7197467d49dd85ca277268ac5ff0ddd344e00f804b1c9a3bb24b1c963082533ee37785a299f308e46674cf1807e01b2675c54f0abe3462670c54f03ae345c6e7827e99bf17242e18185830606142c94cd184461882667c175036d33364b582a100d5330624c8caf80f20fba641c0a707dd2e3e1db8688971707445f74b899712127c2538b8a971331c42518b88971b2e3c64184a317192e3e24f84a7171d329604f81fd00d932860a9828b0229320611b825e98ef05dc0f14c75995e168a4ffc4bf09bd27ee1c48385155d003629b800c93f309d42da49f5803e0e2402a49f388a20dc24f6c1f113d927be02080e093db014c71881da93d7051405980fc93d31afc37d4851805e21424f3c2410109189e20886270095278605680b3153d189e31380d493bb17b430249db808a276627281a293af01f403d856a80e313bc2aa855700e1274e1de84f7064d273e0a880bf01d90af60a9828b057927361458cf89397083c131c09f00d90976131807b04b9272665285dc938f019c09c49c393860b6a4e2c439180d270e44784b8937712f426d49b387e610e420a49ab8d7e1c2a4cdc5e30ba9039605c811481bf039400780de93170c3c2134985883e26062c684e892ff0fec331497784820afa4bac3fb083d25ce1e9856c92df02841f7496b814201b24b3c5b10b0213aa4b1c6a50df5257e1fd842092b70fec2124957862a109a4a9c5e50961252618d84ee8cd319a467f826a8d771aec2544947821a11924a0c31519e124ee266801a88b3121422c42bd84820af2497c6e50b4924a62cb861c92430364212491d899a132c00d491b87f6118a48cc2990ba9116e236845a922f10ec48849159c3e1682489c17703c9244670f85a488b70fd422d490b84820a2c6e5490987721a22482c00f0339240e02081a2920304a402948ff8b2e068a462c025064e231402548fd806601aa47dc23d0ad30f1c2b448f98ab20e9a47bc45f194123d611d825e90ff014c43f816491e3023c015839100ad23be053825e91d7112c24948e9878a1262473c2cb057d238e47183b1077631d2471cc81075e31da470c017017602f4196850d8a1a143c2c948df845a357246ec23b0596233a10cc20f0431236e6dd820b02660a7c13148d587ea1152469c6070c65234600f87aa919f029c13048cd8246058a465c3b10d1123260ab8084918f005406d48bd859e1752458c01f072222be02588ad9c9a0152454c66b07b9229e00f804a914b367c44fc00f0099096e11e825a913b08f412f489982b60ada44bc23b04c1224615a8084911f08ec0ad88e4910f056c43a4883894e0f620d6c157035921fe6e0863a90fb0f4c42a4879879e0cb243ac249199d21ce72283d890df37840b2486b84d2341c13f486787220152431c0a50099217e253816490bb141c1964211842608442ea42cd859a175242cc6891ab52156124856c90a3104406a484f99da0672426c0070be5212e253875a8fd70ba419647e38bf2194a3ecc03700991f5e27d87d585be0c9a1d0c3c3065908661d0806c842b08642e982148f970c442aa8cfb09d11f1e00f8e4e8f7f058c3d5c6070c791c16050839f00d91c060a486888dff0ecc1ed46fd816e385407646f9811636d237bc09b07b51bce04a83d88de30ec474146e98b2a3342370c04119bd1b762de8cea8daf0ebc19346d580820672369c6e90db9198637486608d831be437b45f18dc217c2356c6e10d5918a637086288d131bc475845e98de217a233ac6f10d1119ce33a86728cbb19d432e46bf8d821afa35ac6c10d691a9636086a48d27))) (q (q (ReplayFast.packedGroup 6 0x202a137c5c112223884769865d086e147c2c6842709da032c13745718b4a168c21b851f1309125e14d857107961dac24b892180fe056c68048078aaa35622f3c5970aaa363a2b8c3631c3633942f38571100e24841be83cd1cf61eb424287a11d8e1ee2403c5710bce386c3d68e1b05361eec1b184591dbe15343d045718bce386c672829b06c6153c2b8892106fa0f3473d8459100e11d436f86cf1c3e20da403ced1100d248614d85970b7a155418d89210baa13a42d68ea3083e109c1d4812d1dad116623584588ae3179c70d854f05360d8c4cd86df0b821b64367865d0dce387c22c8839106e3b7c2d184c904d20dfc28f818905d613b222ccd170d5e1b7c367848508b235bc07985710a8a18040ea8ec893370a6c23a846b13353476243843d1a39266e41c8edf1011179e3d88e1b0a9e179c2e0865d0536266c7264ee39d1210924cdc5550636248475884ee8bcf386c2f3829b0b7a20c4237880b0aaa266c4208edf8b4e24862c689208bcf1ec470d85e71dbd3936135837f01960bcc726445587f2115276fc54f1a2e328c41887f5091639422f3c54f06c6386c2cb883108de202c2aa831b1b1e179c45e883f0916354a76dc0cb02653b660c782689a53389c69485551d693b5e2c6859105e61b741bf855509dd3b56175837e9da7107c21b891092430c6c21285550b1e133417a8ce9070202e404083c11242045a28dc425083e032c21b851b0a92244228dc4ef09d2062428f851a8b4f0c6c2aa894909d2062428f8ea68a37146c2d3480588ea11ac4024ed1890e354a767c4851d852486490801b05d60ea4096842499d3337467482909d9b2fa40e28a7a973f032c5cf4ec985460a4a3bec045008210923bdc77b08d611c43be477b902e11dc3bd45fd8bfa168a763c54d1aa515062a08d3f0bb131d62a58c751ae9354e70f8d3f1d850646363819088b711b422d46c99aea354c3644ec588f63b1222dc2fb08b53b1623684730f01363e2de8d8e9d87157c2ec4ec187ea258a497ce97125d10362068cb49d7f11b423c847310053af6009804c9d7310cc55c4eb7890e176249dc4f109d60c7c49d4eb585360434232858d0b221b74277839d026934662c786dc936734644d946a78d4e09aa69acd350b4938c60cb82689c4f0a6c7134e2f852e266a3cfc54b0f3d387e261855f0a8134a67178e311c3e0a6c0868d288f3f153c2a6879e9c5f005400b8e2e872f1bec34983969d67093410b44cf85ea133a338c6710b413ac60c482689377064c4dd4eaf87820dea756c2ed07920dea754c35700720d7a753cd350b453a961fa8b88818f0bcc063801a9d470e641e0841f07fa0fec1c049198b7a2462750c59b0a393a7606b801a88ab122c22a49ab935612a274dc38107820ea274cc081057d248618e89209d270a744cd4e918172036a747c015002e07ac04183808d771ac435d4e8b802e004c0704e89819609aa743c2a304e53a161f480849d0716542f085d4826f032c0798136820b041409a4b8989863a5c5c44e818d4a1b22637cc6f0e1135661888d589cff054405f81168d4f1a9c20a4e7d83120be4277469f992a1a7c4d94e7b8a52132473b48bd8a5222f273bc59b0a2539b62af883e9cd7157c415451b8a361b9222dc3f508b61a7c2094e65808a068a731c09b1a1d068625f85270341398600981a29a0f15d42ea499b8b2a266a141c2831a0e09a26eec313075137466db85a496370c7c58cc19b09dd2c5658a8b1b0bae2c62637c6e70b4509be0c4826e97131b942d14b878552374257ec0b901c52bee21b8afb093e129c5c4841115f92bee57d8c6f09422e1a58fc3f319c12bee2088b1f09422bea43fc08b10fd237e0a388de91b7027c46d4d95812e37724f6c08d13d92c4e5898d949cb702440b24cc1878a3302470c3d111c11bde1d986f6837b02540de4e078a96381a6e6c0af1b9937160148dc49b1b05246c64867811e219a480c0271201116623584589163023c4584e4b845a392a378c0990de139662dc84909caf05fc0dc4def875a37ba3b5c1550ed5394e0aa8de89ba7009c6e949ff8a9627fa728c2ad0bb926ce23989b2999b0284666421981420862452c0a31149046e2dd85bd0236005c08c80810702054c02848f782aa23da70fce1f1c6201b2726c2eb084938c600880131c5f0794041837a9c5304342334e27821a11942c88cdc9c3f01ec03e81e500320dea70ec3d3048602120fcc19703f1386e0868df89c2f172c20f85830b69064629181910aa626ea321c2390375074e0e989bb0d8a190a707c015001e068a705c175037118ae1e6862a9c1301040714e0785f627fa702c54d0a96203a701ccdd03f61b7243ac09d10e937fe25383dc91fb027447e4dfb806a332a6fcc3fb08c903960aa80e49a3b34742ec4def85c20e141b84dd985820afc14b8cdc99ef05f467b4b9d973a07146ec4ded8062135c17f476b8796118424b4567831e064c3b545658aca020c2b34cc7844e026c6634ddd825237726f5c46d07ea104a6f4c461022d37960ce84ee99a3076c3268cd09bbb07d40294ddb859609d26ecc1c11751374e0948dd29bab05cc2f64dd3811601526e6c027024e03526e5c4e91b8f16342124dc583ea015a45ec4c909d10b4616888bc939327242d14dbf827e05a26deccfb04d502d605a87269a5711b46954db7973e) (ReplayFast.packedGroup 6 0xc7c2f185e70ff61b4c0c585e30bce113c68b8ca30d46178c2f3844f0b82197468b86af0992166c2ed873d1c8e03cc20a45ad8b5a2072351c8091d9e20422b8c10d053615c22edced90f350c7e137829b0da6176c08684c71d92248440087b30b22099c23483cb06f60bac18f81328bb71b4c0c580fd04de176c264859b100e1fec22786a30f5a1bee0c786568d47113c37d86b50d821c1c14d86a308b203cc1b584150ffd176e0c587e7089e09bc3fd8d170d3a1b04383829b0fca20dc2af84c30bb6150c15181d5052603cc3d247ed9aca13a23f2c459090a0dac7618e510fc91f9e36985551da60c446ac84e88f4b1bec35a86c10e0e1a8c3d287e1163e1fb23f0c2ad1c011e963d2881b0fce0ab467546a388b2391c242836b1ca21f8220ac6d90d46170432e829b07ea20342e585b1086e3b6c20a480d9d6213aa3d9ccdd12ee0a423cec46b10391e6600880151d391b4e29780fc8ae316442018ce900223a7218fc9ef09d9062e07e831f0bc6179c0c545298b0611a218fc31f03171e6413785290da6131c14d857103151b4e13788231062202c1fa848b197114a63ce80fd04de14a436986c11a2e1c1c34e87b3098e1204761883e8f6720c4405883f06d6387a369c26f0da50c7e07e87990f6626143608707101a3794240831f0bb120363cc88011da603f43cc87b3053615544c286c10e0e3b24294884f1cda13bc1858eb50546176a3d9ce7d1da2379424087b29003155414d831116c91ece3fa87b104a61c3218fc5551cda14a445e831f1dad1e663cc8e7d021a261437d86b501e620c41fa848b08ad1e660868ed11cf915c614d89211ae2042603e849881fb09bc08480fd0536043476487990ae21ecc416847308720fcc36c8ce112c633fc42382f910011ece3cc88408f470f2c1bd4799821209bc22787990f4611cc48b47a3993a113c1ca89108f330424227826f1cfa202c23c8c9d12211b4e411869388f2202a263c10d1a52119a1cac4750ffd065668b8ca30bb1062e76f8b6504ca099c6b240fd8212131c41c857104de1fec37d86930da60fd43cc80fd03160dac65c849f072a104466b418b8ae21b6467f8ed90f4503f613787fb0da60fd42b886d919fe1bec35a811f04f620343d98269032a062c07e8cd68f331b4c1fa826f0ff615c437d86a51d82105406585710df61ad41fa82f90db233fc67088130f3232b2409c813099220062958d008da709bc3fd85710df61ad441288010be70dac64a44c78212131c13787fb195617cc3698917887e244240bc5cb09e11b4e137881c8be709bc48b8816898f042426386d3087e09bc3fd85f312211e660798e4c8da71e7413787fb122d131e2638e7d04de1e641b5829b08b1131e13787fe81fb32e43698cad0292131c05780fc9cfb09bc41147fb9d7e1fea2f9c54907ea169437286550d423a5c1348deb097639f207ec0fd0c6a17ca35ec6bd0b491e662a6854f0f311ff61fa8cac8ff71ff423a846b0ff51ff63fe846f102d3b7e76486dd09d5391e1fa8e468f3b15342a7879c9ab313342658d589daf0a6c764855509d213ac1858ced1ab13b4e2aa801300c60c7c1d34ed188da20c2764c58f099a33a2763c47308da20ca75ac29b052209946ac4e9d81c23932084c29b021204346f289210aaa126418883c506e60e8a6f2c5551d6a38a2084c3110211323e00a80e0972b32245ca84a3191d207e6a9828e83c3061c0f080848a3711ac40f41098aaa09bc4038de50b3a15541d3810900c6146c6ac4109853616342c8840509de042436e4de58032004c2658de49d37107c2e589809c9b0a6c0994d6f9aa60a426acc29b1aa6006c0848ce89aa70994133801a874f3a6c1d34d1981aa35240b2426f853609bc1fd8e1b021a266e23483cb1242126235dc2eb06f509be248826e8b5b0dac22c451b8b2e16f413284cd0b25125e24186bb1929113e2a6854f0f4109be18a826f0a36125c68c844f0a9e1eb2227c5490b2e0a6c2de85d5133603642df8485089e13a427785ad033a107c1328ced02ee0fc4079828f08ae0a8c35a870b1c0134662a787ba8ae315342a787a2892f15c428d826f092e202441c84750b82345c32e8ca3090e3b0c68c8836892f125c2aa83a700c6179c2aa829b1072113c4cd8949025a213a2b8c51b04de125c242846b0536170468b86fb0cba328c35f857108b23b0c1b588151022346626485291a01169e29485b68ae30a6c2aa8cf5074e0f5c2548437083e109c2c68591025a1b744a4451b84de125c2d3851b0ae232ae2a688088ae315242b8451b8b7e152428d45a784de169c655880908ea10f44884cab890a11ac14d85c11a2e180432e86af054611ac7698d530b22346465545a7892e15542b8c3a700c6113c2d3451b853612142b886e50dc619543588ca30bba0a8c6a98cab01e60a442c8858f0a35354e1f88ee29a3303cc148426f84de20c222ac583082e16c2227c58d099a132c74e842484df0c541378497089e261422a4d019d6213b222ac80b06d611bc68b86af08a9113e2aa83a70bce26142274b6589d23464278444f908222f42b28e6d107e122c6a98ec30e0e1b042278b65025a266e21384250b5a2602137c985062a09ba4c2c54f0f6111361f8841e84df09bc2aa85710dca1b8c36886c11946113426485a6889b39b441f85d9089a387a137c26f08de)) (q (ReplayFast.packedGroup 6 0x2b409f8129004e30a40b44ea18bca3a82754c34709713a861a3834b09713a7633e86169d0b00dc0d1819d0aae13a2740c5e10971217e04c885e9cfb05f411f81b49cf7348401b807b009939460dd807f01e138b60518e2c9c9b00d40704e4987920bb41964e47847a3b846624e4385d61e8a718c2470375069602280f7034938a61d683da85eb1634232846905ea1e8a70fc3cb06f1381e64d841e9bdb011458f496f873625ba6f2c45116c1371627e84f9189536b60ee80fc91a7008405781210122234c07f4d95870a37b26bac32d003206e2457c38b115d35c625081431cb5356605f8e528c4f00843134d5585be353e20882fc9a8b02841e0839b00d6004c1bc41b18362140261dcc3b09fa30ca6a0c29b052134fe068826a88473a2421147bf81221efa698ca5b09fa29e2694c5571b8e13ba68bc0271b29342603388f88f4b152c3d24d018bca12da3bdcec50ef52c6e2ac8b1a99fb152c6ba49498aaa252243ac15b10e933ae0468dc49203022c4804c8f8aae323a535c5bd14d527962dd89e50bea33940284ce9806e342a670c25904ae021236cc46f0db1334e22184b499a3160c2c280c880db02740364cad89960c342744cab853e04e264ac3fb07fe0472647c4cd033213aa637c139026a02e44f74c4397c2070453b4c3181020df402841f783ae07da614cd4901a9069e36d81a70ccd125e235849698430c341fe84249817175c5d84bfd8b9a04e25facc311882175c621480182b60a42085c10b1001079e11b81e697bb17547218134834f35140d381f10d6d219e01588669727054c08e4905802a24125b2cbfd151e071461448b3826a04e453580b91166010c0288b1f85d6006a543c37f09960bac2774a738942175c24f8b9294d7006400a85bb023a353c04089b193620142419c48b090e20ca4ffca7d183207145f549f9848a06da4cdcc3718b6175c62f49778806042c4bb89858f4611a24bbc4650216006a41cc10708c91f2615687c8901b20345268dad17351c1601f8704901b20e4406496398422a1c0e28bf4924324845ee81d114c924860e381c914e5245e12381b68f930abc3e4489197d62edc0e08a7c909f2d345f68271187120e60e581bf14b5206e5408c1d038a2fba40ccc9b0036035c21043a580ce0e92409c48709161d3a406cbd51b5a29aa3dec04301c11c2615787bc8cc319843844805817602f42c947fb8ff62f540e48a6a9003100c23247fb838e074452d47ef82b60afa2eccc6f0bb11f9e15988908e8f10ec3a347e5879e0d7a3f0c43b0e991e764bf879c8f770d7c754804c8f3b0c3c1f3866307fa12e42e583a319a612ca383c1971d4d1b760ea83630a89180603d8079057d10361e6808487d708ec15f43e3903a11bc3ff42b58b3617842248c0a849717842248d5483c30fac1f1808481fb078438382b503c203f4206824b0c0110360f080fd0f3a0ad607e82b5087a1ad448842b581fa1b740f0c4bf081a092c0f082b4881b0684206444d85f211323d9c30908491c2e04c8d0e83c307840d0c54b03411b7e6a089fe8bcf0be421341e183c211ac2a585e683c310340f0824b107110360f080fd108a078442081e10f761c2c25f854b08e6065c2e086df0cba1b1c206826c8e170784416470781fa20ea36ec1e1108916b671983d88ae305cc2adc22319a114e60798eda86273a0470342b5856a1ec20f0c1e101fa20ec0f0857106261ec222cc83108da208a189c4bf056b20c40cb83f90fc5092e1fd87b283c303f418981e10ae2178c2ca82b50c02121c3a8829b08b21b0438385d90a72092a0f0c31303c2156c23587548ab716542f18d790a920a6c25f855b049611622adc5950bc635e42a486d919fe38c43d642b58a92363a0f0c31301fa1ecc2c6859107f61c2c239810d0536337467b81d505220ad41518ce90dba16542f18d790a92156c67e81e106e638a424083d3079e16b47508e6a8e17043414d87b30b220a4415183130b2a178c6bc85490d821c1c70046af99fa097a2efc10d098d16b63d28d3f0bbd0c4e2b880fd06261abc402879f0b5a1fda357c0fd06261c2c3cf87e0849711ac68b86af049639223f0c46b0bcf12fc2f3470b81fa0c4c2b887ef0e1611d43cf85ac8e171f843cd46b58a9e152c3da4313862603cc2b880fd0fca121c3fb88351c921ad43858e508fcb1cb439d87e1890e065c20245ad8d821c1c3f044059ca2342413443138ae210142c8858504ce39342d6866301c2004c0318313074e172c4fc45ad8536111c2634405880a35dc2d647a5897e150a300c46b106910167268571053633a400c8015080a10642c18291054603f43f284870ea211ac3d286008fcb152c13a85b70a3e064c36445718ae21ece086829b1336251a3d2c54f0f691e7623988268f3311cc3d4457187f615c239ec4730f391b4e239846b10311b266a08d308d5306bc28045ad853616b2351c3e11d0917ce67f8ed88bcf0fe465a45db85f61b22263c133026a00ec070441587a6124a18fc0c301dd09be1e5837c83170f041be40fd84de0a6c07e831f0bc6179c0c5810d098e10542d6c79919d110d60088c8e882b043414d859104ce11a41e5837b00260384099418b882a09bc07e831f0bc6179c3fd818b0536153468b8ca30d5e1aa42d685f308720fcc24385d9086a3b0c2ae83251cf620da20ac26f01fa) (q (ReplayFast.packedGroup 6 0x2aec0e28a0106aa2adc5508c1d0d32368c19382e5072e10a45598dff15710e661cc8ec29d83025c5504e5588c23392714c3831d5937fe09d813f027a2a7408eca9f017e11846ac811d1a1f0a6c09c4cc781da2a721cbc22901360ebc3118d0f0cd60f7423a82e505be15341cb45fb8452026c1d781c7039a2a945518d2315422ab40a085fb13a60b741728cc71a1e2acc25183831bfd17ee0e68aa31542071c5528d23155a050404d8229075e17ea6ffc7a31571344e4e78a9e914b229455d8af38386049455148a586822ac41a68aaf046613f41de82df154222945568353064e395455a46698cd20a02282c20b0e09140e28285028e3f129c24f8b6a8e2f1c4c38b843f0e3d28865108af28f870ab415787c28f8b0ab43e247c1855e1f02505c29914151c3e39280d10e1d2c766898b1d07162ad2689c391070a2aca614c2df13a518662cb8618983b0ebc6ff49fd9b72392a4efc9fd13be13f44b44bbb808a0c8a5d7c0891a252e9601d80e2962700fc2cb859916252e6602180e296270bac5d24b09870a38a207bc5970b32004407b4adb812a3072568c5970b2a2b445d7843b032620f2568c5970b2a166421c843d18512a061e8832c93c72a0427c84fb13c52a064b684f712b1296671983da949b29345dd8bef03822a02526ca590392070c5264a599736073c52d4a0b852a054c147416b82d6296450581c7141129660e481d115a105ae56d816b141d206e3fd881a94872c4c5218a469497290451fcb67039228fa520c1cf0386290250dca1b1496288c0e28b0e94af031408a4a4b9612071c50c4a4994ae29645cc8a4914ae29645cc8a4a94b3295c0e681cf03862962524c1c714913ace02180b701c13a8619784e893030c544c08d509a6f110c4ab4cbd8a2a0652584c1c903a22c225adc55919792bd62c2858f0a252bbe69b8aee958f2b1c5ad812715e92e660e481d1039e2e6222bc3f908ad2b260938ac89ccb048c0b24e558d0e2a2a49dc55512753736223898a9b8f15542744dbf8636371c4a44d798a9a11f43604d579aee0c3c1fe83a69aab0a646aa81df103d355600d81131add34661b9848d08c52c662ab83211631345604f806a9a0b13340cc894899c7019c14c810d02690336066826a97bf165c5ef4cd382ea39941ad4c99812a024c4ce4c29832620a260ec04b115322a430547af8326063c3d74bdf8416067a5d7c5970b32064c4104ba5873a0c8a5afc39f1db92cb604a8e8c854b00bc6aa41d5854a326416381d51d6511762cc8cbc85e70bcc22e83809657155c2754b298636107a533c2af0a4a341468a85a2900305544004a579652299c52b4b29965207140e08bae96532e940e58bde964f128c0b34b258126088c30f4af78ba604d2578c01900220a6c40f490382ea240a574c5bb0ba92b2e056813f1a3101b6019806c92d700f44b54a998086107a519c2af04fd288654c8a2114652b162aa84f0958702e405e8464953304a45194a8f8252048456147c5855e1f12545c1410132188a332cc99054a199251eca3d177630740df8bee947b28f40e681c317a928f65d381c7173528ee23d86c09473178422285b0946f2a94578812315ed28ce5658121158928860938b5e832b06542928527108506564228523108d05ae0e28ad681cb28dc161849d01ca022c0b5863d1bbe28842f28195083a12e4750804f062a0d1419788a7080e1274161816b0c7a1ab451986390bca12d425c871d11ca05543af8ca9044228e42938440947328c45458a8f027e0ed43444a3394662a642168a8c946f17940ca841d096a12e424a80e5009e1184472871c945f33544814a25816603fa510c5e5032a107473a84b491cb0a7c09a48d1830a078a20bc3cb08c236420cac08b1d4203940278cab11ca101c24e82c3185223442f2816b0c7a18a46e68443097212d40ca84171449234624e82c301160394468816a91cb17944728eb0943f0f2c6c848e58bca3a84072804f1956239400f8cd3058628442f284ad082e0654574813d0f7d284609f87be91cb334c256841711ca0cbc50f48e5944210b45084417895a056421083ff01d9065625a88f7084104ae1138d5681cf046c32740e59656174c76085e5082e048c75080e701ca0b5c72a812b144a2c941a281d1165904ae20b8043023e3a42072c49d01163a8420b8043083a039c7608b2b0ba615242f284b50256048c08f8305065e039445386091d220b0c31f8169028206541658b28832b39d459340e581ca3a4451d40e58bca12d424e80e505963a4451b40e5858623940ca80e519c628920cac19502aa35ba472ca39145e02fc06d4195828205a431f8195044223920cac4810c3e0ef40ca40e79d82105c20e8043023e3a84161849d1d2204fc0738123011628f40b4863d1bbe229c216832f14752cae76085e5082e107425a80430246047c0458ea1058612742cc8d7901ca193c2ea832f1d8a28f45958dbf0c7a377c453842d14753b1608f8ce296570b0c091811f0116289445386090c7e05a40a08b2705922ca66718b2895d70b941da8326947b022c51e8b2b003e04fc509c7ab02d1105e20b84430841105e0458ea10252048c08f804f0bca0b0c24e841707fe12d447b8a13003e012c304863f1b7e05a4575813b01d93b0e1e086ba9d8317947584ebf82aa045275ac15901e13ac622184b89853) (ReplayFast.packedGroup 6 0x71c0e48aa91176280229bc15701e101d61108015036a01d2142c015036901d61108aa504662af42b58aa504622ab41108157058208cc55e83cd15660f4455882e507a62ae47398ab504562a9c1128aa904622ab403a80ab002e003c13d8d5305160a1454f84511b1a18cc31b8da30a6e37bc5578e03154605bc2f8802314020d346894e7384662af40ab83c71dc537561d88e951e09366e29e8ab2950300641968e4915022acc55e8d9b154a05f429e8aa69b370f3c55c8e9504662a846afc1431ce525f61d983bd156a25f45584cf99d2a012a46ec3b3046a36a2323c6030d123b0c55641738c0619fc30288dd06720d145568ab1155e08c416f8cf9154e05cc6ea80ab0c8e08f455e88ef877a366a323ccf9154e237455686090c7e180c3238157119e23bc16181ed1542076c725814104f62a7c775816299f308dc75d47d795621f5c27984f709fa2aec552835519f22adc5518d5f0de11f5e55882df075e0c9c6d186990de118ae5578ab105be0ebc74a8157079618ac55e8aa10fae028c45d8f2f126e08ec5528aa7155a13f40a08eab1dc91f5e3158abd15622abc5008f0f09e61f5a787c3af1d2a2312315cab1155e2a840ab83cb047a22ec50083af1d2a18ac27988c48c570ebc74a862b10fa2a9c5568141045a3c12786c3d102ae3c2e11e88ba9ccf028c7334dd7847a375a77dc1c706a62aea77cc2df077a13cc19386870c160094579caa110e7024402547d789fa190c552417f82ae088411488bb1551055e5798ab502fe2a940ab83b1157205640ad85ed8d022a720abc873155a055c0ad8a9d157217b42158ab68bdb1f5c50085ed067e2ac2439caf3156a3a54550817f154a04ec118861f0c7e3be454e81591572128c0b4807900fe0b0c162826115511f5e0bf8aa510e61f5a58ec66b0de121ce5508af3156a3a542f68ab102fe2a9477d8abd0a0e0ccc5578f0b046208ac5568aa702b618ac55c8e8d163a128c4394f0b8bda2ac41998aaf15e62ad474a813b1e0b36a46ef8e8c9df72bcc55a8e950bda2ac40bf8aa5027608cc6d48ddf1d1a0ccc5574e9581322a823ebc1c9157517b65798ab502fe2a9409d808100fe0ebc2f68a9d02ae05645568ab9154208c404c8da91b461f5c5008429156e3bec55e8e95064e072416f8abb06922aba77dcaf3156a1f5c500817f154a17b454e8aa101320ebc09d8157155a08c46d48ddf1b4613f4690c04b000a0c9a3ebcaf3156a0ebc2f68a9d027605fc5528aa10132055c55682311b52368c0ac8ab90fae10a455b47d786aa0d2c55d87d7155d2bce0bf8aa51a42280477d8abb1e0a2bcc55445ed82fe2a942f686809e0b3bec55d817f1e03071c5524efb9a420d4c5004d219a422aec77d8aad02ae056c54e8ab906723bfe2198ab09df7348455d817f154a04ec03f82311df22a740ac8ab91542024477f8aa91e023c1431c8efa9e0b04ec34483bb1e070ce45584f018586233a77fc17f1dfb07145524efb82d212841a78ab69df305fc778c27115493aee0fd88ee83d706140f54d2182fe0724552468184e22ab22f6c15702b63ae454e417f80fe06d40088079009a280403c807f036a05d455181cb155209845008aab03962aa41658aa102fe2aec5008091155a04ec03f8d211cfa06ec5518aa70a1614245588abd077a3b946ef890682ff05fc50041bd83f6097a0bfcebb039e05d455140e982ea2a8c54e8ef1048a10cc55c815b02da13cc0de817f156603a455a80a703962aa20bfc17d02fe09140ad863108c237620decaa3153a10cc55c816d002202141e283cb156a2acc074804d140103a617280231dce06f434080e90bd93bc60be8aa702ea2a8c00c822f157a06dc4438ab908662ac42888a80836f08bc55e822315523bc40db4ef79dee2aa470681cf15453bde1118ef59cfa2a9a779ce0d1545357e01882df075e1a646d1842d064e2a7421484f31572325c0ac8aa702e2357c2f84d9585c236524f0c2391552091c55e82210d1218e4041807f0bae2ae424c849d15420b140b4423f847e2a9c11c8aa9048e2af4110808300fe026c1d989c11ada14f42eb8ab31572126c2258461153e278413e81029de3142455d807d00f201ec7788a0111763b4a778c509039e2aea0dbc0a7156a3bc40518a0103822a9403d8ef515623bcc0db4ef59542028c500813f010e10cc4838ab90c06377c3448ee5045e2ab443e8abc9de7006403e832c9de30eb41d78ab31c922ac2777c0a315520d0455d81c7039a2a946918aa29ddb0cec55a4eeb823e0452774c141044e1a22772c22d1b513b8e112822b15523b945534edf878e12b424c4d13864e13ec55d49fd829a052468941b382fa05d414c821d0ab2085455381b3003227f455a80a71d5e021455983c71db714f455e49fd82fa005455081ed154e09ec0b683d7075e02644fe8abd045e3b7a4fec17d02ea085455180eb157627f40e78a0093fb05f40ba8215156a0ebc0f68aa101323b6c14e813913fa0b2c5554edf83b636e44e0813f198d27f60be8aa702fe05b400a8aad051e3b0c1168115138227f454f4edb82fa05d471682149daf2a8c769c1cd15513b460518aa90682073455d4ecf86aa2ada764c09b07b93b161aa8aba9d8705045504dff9a422a8a179c3cb05e5344e6898a9c872f071c0e28abb14020e5c1a98ab4872f13f41de809b0bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7045518aab05962a845568141037a2a9c3238ee51b4634820d9ce7d1c1a0872023cab10106097c1d58083023a280403a815703da011c2e9826103fe08345538aa302e207045528aab05962a8409c8aad0122050411686210c86388c32681b31c961f52023c08304c2222c44482d11555002e15e8aa5008e002c55e84fd15620af4552817f1576011c0058abd04660ce455a822b02ae24dc55384f31c92366a115c3cf06522ae2023c2bd154a05fc55d811d1402011c44e825f157a088411d84fd15620ccc557802502fe2aec08e8a0106722ad474a83b30c8e2bca023c2bd154a13cc0bf8abb02ae095c1788ab5072e2ac40238aa704560ca455c83cf01090ca61998aaf023a28044fe8dd4808f05fc55d8333023a01d40ab81fb126e011c1948a8100350e5e15e8aa509e613f42b28abc85e32aec03b8abd09fa3c0a15ec4f30c8505fe08e8a010392073c7798aa4823b0e5c2798517023a17ec554411d8a2e047455e88dd1576055c0bf8ab5078e0bc20bfc517072e13cc0bf8ab1023a2af40ab83af0c46091c04283cd057a2acc34c82e51d55145e46e8abb00f6028c5548517154a07346ff451791ba18ac55d439791ba2aec28b8aa5072e18ae03d807d0ad50e5e0bf8ab111ba2aec28b8aa509f6047455e8aa102ae188c1cb8aa88c472a9446e81c7157517ee0bf8ab1023a2af45508157072f040c11e88cf156a02145598e95075e0f4c1728ab9064e128c6d1869907b214cc4fd417f91ba2aec08e8abd1e1a2aa40bf85fb11ba2aec08e8abd1e1a2aa41cb807b199e3c022fdc8dd1576047455e8f0d1552144478045ed806e39721cbc11d157a3c3455483d111ba2aec0ab82f1810a091c780411d91ba2aec03a811d09e613e427b8aa51562325c55382f1154600dc0ba801b05da366a178c8dd1576047427b8ab11da2237455d811d09e613dc55884f9154a325c55381571b360f247978ed2823b0bc4558811d154a0e5c55488a515562a741388aad0476399a11bcaa9154606f611b81bc823b047428bc8dd1576190c7058ed682ff0734551411d85e22ac41de88dd023a2ad41a38aaf05be0c9c6d1855d154201d40ab851702fe03b454e8e0d1cfa348c09f8aa9154e2ab47608ee482ff157446e82f10a2e39f40bf432b845236a20bfc8dd1576047455a80a502ae2a9c76b8f2f0782366a08ec11d156e0bc455888dd157617ec5548e9515420d2c55786810fae368c55c86990c560caa08ec2f115623a541de8aa1183a1a643358da3064e0b94214842d15662ae454e811d079605fc311432b96122aca178c2f106560bc41e18ab515420f3c55c84a3107e0cfc25942f191ba2aec03a85ed1552071c0e68aa5154600dc0ba801b05d20bc474245ed82ae028c45d8f2f04762a9445285ec91bb23741a08ab091bb14dc54e842d1d9d233e1e68f0a823b2a840ab8143027a047455c47d5822a2a7a340c3af0fa90af655083af07a62ae42518ec8850b0f3c142832c856f3a541228247155a2af40a588dc850b00641768ab3192e245c76d8aa682e7382c1cb8aa480ef2aec14280a5140205cc5548efd00f601da142c17315520f1c0ab8285154a071477d8a00850b091c0424173957623ec2848aa506a628041a28aaf004a2aac550809110e605cc0e08aa2847f050c5c741ab82ae1a8c7564103814e375a064c3ab02ae032424c81571951032612382490d022a9203ac017047e2ac40648a9f00ea0eac1dd83b511ce2ae203ac103157201d474a8ec1119e2ad455480831d7501d629b8a9d1a260a14552823f1562261c5568075047609245548397157901d629b8a9d050a2a945558987155a08fc558842d156e032454f807502ae27046dc81ab13c22aa416582bd056e2a9c13d81db03da09724f0c1c5038e2bd24c3c537153a0a1477848e7956611841c04285850a08e45548ec10a6e2a741228aad02962782467c157010e3a5404283c51569040e29b8a9d047e3bfa064c0c9155a233c0ab898702062af40798017001e37244734af59d8a2802064c0c9154a14dc1388a9c930f040c55e8537153a08fc55883d31d71239e1608d531bb1233e0818abd01922a9429b8a9d04921a02081c0c9154a08fc55888cf020603245528537153a08ec3404103847e2ac429b8a9d02ae040c0438e95010a2ad41e28eb8820708fc55880c9154a040c467c3971551040e29b8a9d01922a945558271155a08fc55883bd028a01d43118687138235b427e80ab002e055c16582b704f6040c2258261119e01f455a83811dce2aca064c0c9002a06e2064c0151a8e2ab40648abb0a1208fc5588abd077a14dc54e814500ea02ac00b801502ae261c5548ec1036a39f44e08083154e35b413e810308960e045598d8d09362ae2064c537047e03cc28f80c9048e0a12064ccd115ea144c2c680c8847f14dc54e8e73154a2aac1388aad047e28040ab8ec31dd6239c5544eeb847e3b8e0e28a009d8708ec0e28aa89ce708fc5008e73002a142c7118abb03a22aa211fc537153a0054550813f1d8608fc5564ec39ce6055c19583411dde2aec042823b048a3c04554423f84e22a940da823f1dd93aee29b8a9d02ae3aea739c0171ce60cb275dc88f014e2ab47978ef09ce70f0c55a8e950a6e2a741d583cf1572053403a86890c0610ac55b8331067e2abc7468a009a2704fc550456b82ae) (ReplayFast.packedGroup 6 0x2dd2668c0b31795331e22583789797112c07f4b5597962d52657c2a100ce156410f4c7982860592635c41d0f79319e2cd85b496a72ecc5cd84fd1779298e0e58a6291a32f2c5a942418b260a3446841eb848207aa632c5550636372a612c3111b8d30762978315088e3a6c2d848178a5e205c29785b10b0213b24a0c583088e2502402c599100a106c4be4aef899a05d42754ac195822bba563c48b0f012b06563812902422b025cbcb97094e322a22dc299051d0dae1b5845a98130eb41c483d91c66015a602cc9b08492e8e16f8ba297a310b42158c2497972f2c219842b18cd2f2e634842d18d52e8e1de8da6860310440178300973302646af4b4988522d22200c4030802006a142c55905092e462a68778971f304c5c5c42d16812e1e1d783b3075a31e25afc3b307b92d4601b81a2965f38245cc84ee965300f40d14b23993a210421c882c946b28d409e8145165d28d651a8b22952b2a543bc847710150f361e6837a95eb026c584428982a60a2452b44dd897a064c26e4297852e0a3a579caf31722127c5ca4af389422e5255ecc651b8a2fba38ec0d10e392aee1d98e62957310b45f24ab7857230d255ac25d182d2ace1118da8956310a42158b50955f16142c78514955b019c2ac83a695570ffc06d44dd8a461372554cb290b1a2522553c353075129d62958a74954b15343ff4aa3976e30640df8bea9537023c54d4aa189861aa23e7c54d0f9d2a7e00b801301c51fb664787ec953b0ce47504a9b87120eb44514a9588ea11f43c54a8183261b22532c08d114508c603280da845b08c41168bd294c31d6c39d81610e3915f60c48b8683d716142be858b0b2207aa528c0c11b3d29061578e00923304f448c48d3827a234a2b5c0250ad528fe0ad8ede940b026460e41f78a9e07da4bbc01512ed22ce2de88b28f3b110c3ce4a01838a2e2a4fec3b5140927ee2f284b484b7029c12d41a79ad2069a4f9c089114d25be1e0896e93c30f346e449db82a234ca4e1c57f0b0e159428c83d10b7633946b58050930f02845af46c98a961b222edc54b0bb525de00789769167171c45941f98aa607e24bec0411a1524660458e64922f036c06f804312e9239e0f88e9e91bb054c4f342438486244a467c55507ce0c441d148cb848a06ea45dc0fd0ab2363a452c4d10a6122761b087eb06bd222e2968d609113111c4bf40c3816e030c21042338bca0a7c4e18232873325d41cc891a90bb156448c48478b2e36c241cc55f108d1406261855f0a01209673e81bb048a0a3a3ebcbd304fa2f823eac4450b7119360c986568c8f0ebc1ed462380560bf474e8054836b10e40da42c18492056c16086228c57110c07042c182b609241e9849b021a0b02313c13f02c9188e47282be8c431424718460f86222b122fdc71b01a21d2a2f6c1fb0bd915ae6b88de110e514de42f8d4910a1146e05786268a2f0edc4f94511810232ba242c4e909960e9a229c0b9022d0e9601d806a872f123c41c432b887e2452194c329065628fc1cb84a314a10e5e5d181c914a90cae52081cf038629942518a6086530ca45b68bd109462f2a194c329065607045ba84a318110cae52384a315350ca654a8c0485e30a8409942bd802e004c06d42b78782350a142c3e7075108de242883e8467179414f82d48457183c13442258aae13ba0dec583128106de15787dc836b0fcc17d8479082506ae0ad849882ff156407e41739d8e146c41241578ab20e920a5c39d1da9047604b832a81d30ab422940c9853e0b5a03bc099119501d601f8b1e808f027c0fe8c80801701d45528537153a011c00580771c1a2a8c0db8ef480ef01d4552811d1402011c0058aa9015208a455e8ef700ed01d6555804704622ab41128ddb1551011e023811d01d2002c054807515660324558807b035501d629b8a9d07720edc03a40e9808e0324558800b00fa01ec0ab80a712fa2ad455e83ad01d22acc55282ed0ad6217455d40e981922ac41d883b315722af42888284819314dc54e83af077a0eec55a807580ea2af2023c04701922a9429b800b00f6047450081b50376348c55181cf1576142c0748ab0819314dc54e800b010e01f403d811d140207142b58aa91576029c55a8aa1027e1a246d486031b463a340648aaf000a06bc36b8333156103260058087023a012c50040478a6e2a745568ef1008e2aa4556811d140238345518023001614dc54e80a7156a052c0438e7d154e3b946ef8cf8808f14dc54e8aad1de2002c03d804680eb032455c400b801601d4552811d1dc501d608e8a01001605fc1108173156a074455d822b156206f403a422b8a160ca41428ab880eb2abc08e8a01001605fc0e58aa302e62ad416f8e0b00ea055c27986d701da368c15b8a9c82e705fc1238abd0016047450081cb1546074455d8339068a2ac45578ef902e506f608e8a0103962a8c0ba89da82ff002c023c11d1402072c6ff400b955205fc55d800b008e2a942858642808f2aa4023807502ae08ac0424047808e2a9c554800b07920f4476d8ab2808f047450081c1046d002e005817f15762ac40238077157a0d1455782df023a28041a28aaf004a0ef419386870c162bca023cab5008e01d40ab8f2f154a06f4130822b84762ab41388cc6837b011c0ab8f2f154a2ac40de8abd047a02120dec3af023a280474a800b0466)) (q (ReplayFast.packedGroup 6 0x10e42ed46a9995212e20eac1d50d510c863c183209017004403447e58fca22723eec83b0aa2202a171c2e307451f6e23987da8e7b1f7423987d288b31cf422c47c1855a1f021cbc397010921363f08762905f0d1425c480381063a6239cce6b08e639b223bc477100505860b087388f1312443c4479b9072137a3c4c83318b51e1e5a58c3504e22fa2327c13d027e193c69e86828e230abc388478194062b040e08a368eef178c63347698ed213e427d8c4c8ed32f9427b8bf08ecf06bc51b47318e6229c452981c517551cc65ed8a6317411cbe5cd8ad303e62f4a389c021003e002a377c09102d11b661e284b48da7290c072816a8be73244607853d19090f8e2f983e28d531aa46df447d8c6212ca23ac47508de11f43c046a98636155461083a7007a3014682806900fa02841c08cf48cbf197c23e846f0ed1197e3b384710f3506361fd818d05d611a22fec47108de1dda2f3c1dd195114d6653853514651366261855f0d5111362278e2088131e1c369846d105d0c8641784710f110b8e724835883530a640d44231897e136422685f883ab0c6c4ad41a984ca077c66e8a0b08a506361fd89851bf102c605887e10bf902c62fe80b109da03362d186e50caa10dc7448956816303342fe84ed0bce1e7427685a30dca195437384370f3e02c43a0826b0db2032c4af8750819b06a42fe84ed03aa08c42d186e50caa3a9c1358189016235fc2ab8e4b0e2629d42048b890e3502c62d186e50caa09ac753802d0a9612fc63a818d016228ec74b80cd1af20b8c679423189da168c37286c5086e36f4065842705f233f469b84370e3235e4118874083ab167c0d485fd09da168c37286550bce392c38b41a98bfa1cec0d487e0816300b42d186e5097e31d40c68e9701620b8c4268850835313b42d186ef0ce61b8c32f86e51c76195436286e7086e0a84134826b1b4e06240658421084e257c17c8cfd0ebe155c19081d503521cbc398854d0db106a664d85911aae077c0d48e8708b5179e2d186e50caa1b1421b826b0196109c2f383151b7139760c982689c9734fc3a645fd89da1cec2d086e30cbe1b9432a82ad04d217f40df82729c7f39f410b4e338326136a2efc4cb0bbd388e10e8e3f043d375e0d0875e923b036406b891c96f307145bc4b1f838a30420abca15163e055a38ec71d0e9906c626185610361355e64d81df1b491dd6711877496bf22246ab48af811222ba593c09b16bd239e04488e691070264441497781322c9a49dc30b127523ce2f284b88837106c6eb411982a60462265c01712ed0c2e265830a83d70a1c0f547b387fa1eca46cc13d11e604fc69e88d888ff171c2e2821f08fe0872713c5c7006600d409c432b88e60caa55dc229157522be01588ae8c0f008430344858aaa12126edc0971dd101de0a1807691070ebc4414b2782862c9a2edc4790bb51b766c786dd1a11179e2f38cfc9ba3004c0328043074d260602183229043017409c478388d611dc3c147878da62082349ccab01722392119c44304ee08ca307c5cb0b9a085a2f9c46d1bb5149e0868b4089db149c30783150be630fc28f8dd11a6a032c0c484250b1a13b22f9c5270c1e1e74221851f062a26042a4855712ea1e1c2f9872c8c1f183c29342638416098a307c7e10a3e34d40c4860f0d262442061c0c301dd388e23587769c1316ec42345278a4e1d7a6dcc43d107511ee23d877f08ee208a23dc47308f61e2a384c7d305521c22118c30f0ab2198c4c5897f07fa0ffc11883a6925f24bc3ff847d0efd2d765c18b7f08662cc2557c30f075106062c8858503022aba564c0db00360c146024a8f890e36e2087c299002e003c40f8d6f03ba043c0424a37946e2a3c5648b5c9a5b0fd46964d859d5a3612562c0410035202618d8ac48817102c6e847878e8a1b643aa477990121de42378786901311f42388808925f11ec23c87788817102c497430d861a2062700c2a1108d37fe05c8af686170c2c6e34c658a4a20aa627c03d008204e2562c51f0aaa319456280d7189d32ee2f28cba8c1f1d3423c860e8d271534307c60f0e890e56349839510451a4e23986929bc312e41f68d8a9bb711e44044dd7817a1ef23f6c5570fd932b62a787b8859b01ec04183ee85930b24166448f891e12da627c51f195a165c274858d0b0e160462741618e3605843ac4dd5864224726e5c757087e1d226e2c305103136e6245882e821301e40844db1893234860aa84689a33085c594821a95332a642104c4f92fa109261fc43d0eb5123621d874886ef12342318d191a020ddc7574c3d85422d060338134939317940644233846627ea3d2cd2113911b0e2cc8cba8d3b1b0c34e87a4922f2b0c48b4adf884e04e401f89ca91eb23d416a4add96822b7c1c4838515b92b7e61e839115bd2d065708c4f071630fa59bcb41166e072c5164d3384ee34ca6d3c26b0196271a6c7c2a11b1d07660ec82169b37273c09947e38ab23a4a25ec193097a1f8a6c7c55900ce08724a3c26701b51006713894703be10026c6cba50036326c184c309083d046614581189ad7029c7974d5f85be0bf26a4c0cb1b79350e6238beb09fa317a699c5e5053e0b6a690c48113f5344e5e68a970382301a685c1bf10b533e62cb855719b12cf61a78d009497070459e4a39947211142c18420948f292c5b68a470382) (ReplayFast.packedGroup 6 0x57608d82250b7a0ae40ae42258b7612420cdc07f0b7a0e0c24e84b9096e0d5444c80010db619243b2868b01ea0ebc6ed892c82af13942e380c70706155c10d88f9075238441b183530f0a199c00086f501ce1adc1de802b045e1be434540c7844a055c2728d090332066c15089c7168202e406388371b31089611289c705422d0405c80670aae242c44984cd021a24e20abc30b054224cc4e380b9168104de154806702ae19bc32a8e3b04d604dc14041579c8209345a08caf01e615f2031c5590d46018c0ab4a7d81222162277c59709de17142c947c98f9206843e1495b980230ac0e28a90848f14241238cce8e63256c39848d194fa23424d5c48713563ada586c033043212bc1f38ccc918f118470f48758022231a160c87505812a362258490833b313c0ce47b781b2326a330c193031e1eda2d3c59b0b4d17760ef80fc84e709cc33085dc912f180444b494192821fda537c1930ebd29b60cd819900351c4e389804a94bf29b45378a8d038e297a537c1d1038a2fea536cc2714de07245ec4a5d8b2633540628dec92c7258c52e81d103922f5a52eca6d038e297257fc3b51b512bce1c888a58c2219ec6d182df0d020bfc27988a495d3172c1d44adf8cd6191a560c139026a02e472647978326063c3cb4ab18bc60322555c5cd0b96097471c893704392a960c787a6952f301c61781c5152d2a56221898a950f0f9c5574213807a33344b58213095d293e06f8af894870eb41c286f2945700940258b2d01222dca514c0ef01e2003c1b44a27944e30ba391ca43150e1c8a513cbd1168a10a45a1495b94562a5451381bf12b610b45144a27949e10b45134a95973a072c0e28b32950f094c3964737855a1cda525cbcd185e06fc6034a4384a61cea515ca43085a2cd45258a2a950b10cc54b4a7d95622d52538c0831dc1299e5e08a8503822fca529ce7d0c860852521c95b1751257e1df83bd1891255e6df823287772f941dd8bec8c5f14c40ca862e9283094c3da493b899a24946a849398aae388a499cc8f0036066c49d44cd8aae13340cc84ee924b163458c8c9a908316ec3f14225863608923f4cdd509751c7e4208473105911fe3fa84730fd111d62e585d305b50c761848819063a0364213446b88ea11aa23bc71f179111ae23f846b08ed24766e28e06922f198c555898a9217019c15089c7116a04d2031c0631bb923b61f48d10916b02e43de48939d161ef41d3483786920d3c50a4831814a3442417c57f1a0d200600c8e608ffb067c1cb477587ce3ac23b7c675125917f61cb81891d4d123e22185e502b612e418683e514a511fe23a877488d711ac2fe436f8bca123a184c3fd061107a64a08c1c8073013471382ab006e004423f80350b1200e421288b50e1e16f40f48925126616ec00985c5074e0dfc49c889307160dbc476812703ae1dba3efc5c30b76124425c83e7031601441f28df08fa7174c56f47cf80763632120cdfd04811eb62408af28f4b245c4af46e7827202e45c9439789da168c37286c5046638cc3af437786ee0e5a36cc90b15ed1a8640084988ce3092416b45df8542382229cc08f1811132e36c84b88977163448e842488f313bc1a684ea88470144165842e88032a1c028430d869220ba159cb19061908ce27682b3019a08ca17acd4912ad08ce1198423056613b417a8315044b089448e8d28865735244af42f58b421b9c338844f0f62347c3d04233884602c411982b386560bd42ab84230162165c15982250b0e32ec64e42b385660f8c195843705ea155c21180b109da165c2008a7514e210fc4188ea5107d10062f28cbb11e63aa41a2862e86570bd415984ed0b421b942ab840105f2089425d84c91d2e13b42d086eb0d9a11e41fa832a88f3136441b440189da168437286a10dd61b341958deb09b229d441b432b89da168437586cd09b229d441542b385ea155c21184ed0b461bac366832b01620acc20084ed14ea1f4c3ef843f14ce20fa200c42305ea0cac05882b3072a13b42d186e51c7636f448880cb05e203cc6fb87ce865716ec2ab859719b202c217ac4ed05ea0cac64e867086570bd422784ed0f520cac3d842f589da0c6405882f509da1e542008437055e1e92200c44f0f421ea423c891085eb13b417a831999f63b6217ac42301fa02c418c843705ea27ec24084ed0b461b9435887a10f521eb41f18d2c8633108c05882f5053e13b42d086710dca1a8435887a10f5214e43d642f5853e177a119c59f04650ace265810d05ea089418c83071aca10046aa8d5303be056c1598dd88a731ff429c8d2a81a303446db85a08847108c49784ed148629c65528e20948713b452185a30dca195469f8b909487108c497865f89da3882226c7a91a7e1db2211c315089a10dc4ba84ed0b461b9432a84230b461b9432a8ed9089e197c7104423844a1634211444d889a13b45218a95122919c63388ed8889b13b418a84431aa225d43bc858d044a1132531cbb714fa072c60c4a5392ea126a521c54d0e8928ee0aa8084946f2ec45f081bf182128ce59e89fa8fbf13643ef4a1d8bca2ba23e9ce6b194e1f4a505cb0d143a070457f4a0398862ec23ccc7990f61261615581250435256e5ce8a5f037e29ba34ec69d09b520465058116801b0b9400689fc8f07190c0644263807a098a2a8c1af1022154442145db87e6))) (q (q (ReplayFast.packedGroup 6 0x15c5f483b10616296c0518bd5044e088c5f08bd304fa1a5c4e88dc105ee2f9c17283890a2e0dc42198b6108962cfc14589da85ef015c5f4808700f60e046758b9b02ee244c6bd81ed05160bdc02c438187060e445f182eb079905365f8814d17aa028c52d8b7100ae2fa437883698d320ac66ef89f2829b015c5f483b1010e08a459386950d121c040a6814a83372fb45b8809f17aa015c5f4819b17a6090e1118b988337027c04e807b101a0804489411997da066c08c8be705da0ac4569809d013e2f54114822317e22f4c1e6805f04862032158cbed00ae2fa41d883690c22185c6ef866b04fa2f5405182b086d32fb40cd811917ce0bb41858a5b01462f545b8822904462fc45e983cd070633946758dd317362c2c561817715890c6643789f28617015c5f483b1010e22a44f942f782462d8208cc05717d20ec415486990d2e377c33d89d11b8204645ea809f01462b4c158c9f314b5046602b8be9044e08a41118be117a60ac4569811917c60ccc50082e7866a296a08ccdef10ce112c228811f02322d82158c24d013a296c40d805717d2147c1998be3004a0e1417082ff03961a72154c05717d2021c1ec838915a6027c7648bd48337015c5f48bed0762066c569809f17aa09f45b8805717d20a0603b869484fb015c7648be884570cc45f5419b83362dc2112c70103df273c5b041e186662f8a0cdc05717d22fb41d8807700ae2fa404386030d2a0f641c88be3066a229c52d41739616055e0fd8be6814307ac17985030a7d015e04380a1014a2b4c52d801f00962dc40ab86090c7e18146e0860300de029452d8b7101422b4c0538bd5010e01ec02b8b0b0252345c480816311ce2e6c0f682c517a631dc0bb8be104f6273430d8b6080af05cc5f586051b82015c5f880a514b60284569801f16e2029c5ea808700f207840f78be508522fb40fd8053070e066a0fdc11f02462d8405c8de883df0bb402b8bf107d20f320f0c0a5014e2f9c0f08be50672206a0f0c17317d6180c33f805717e22dc40538bd5076a2bac6ed842909e62f8443e8bec82e72dc402b8bf10332029c5ea80a115a6029452d81e116160cdc0b941e18c0a37040948d171202066e4738b9b03da090c5e94199828605045f68a3f17c105ce5f286090c7e015c5f88b7101422b4c0538bd5010e01e40b983b507762f9c2568a3f0ed62f845b082c5119905ce3018ddb17c228fc5f6843302bb353459f4057814e2f5411480a514b60284569801f16e2021c439860300ae2fb41df81430d11015e04380a7014a02845698b7114b6007c439880d0c0a37045ea807b00ae2d8409188e700a62f4c0f6891280af18146e0860302ba2f8c0538bd50452029452d80a115a6007c5b8808702e6376c3448be1027e2cfc05f805707162f9c2308d5913b6047c473828b17a5015e02b805503e2047c6508bd282e701e403d83bd07722f945f38d8708c2078466d415d814e2f5411480a514b60284569801f16e2021c1978be5077a21cc301868902af04f409f814b96c204de4e78b3e81cf2bbc64f40b581ce04dc0eb80b504a6199209bc47b01ce07b407e873c816b11fc1ca81370342052c40380b4829704dc073814b107e149418c414b8e7204dc2398c651a3904de09b871f08f611642dd8597053e178c30e8394826f02d438f80e7032e07b423d80fd0e7a075c09b82a310d504de23d8137049a2ac209bc0e7032e08ac0fb40f98bc614bc3e540e781ce11ec1ca8799018e04dc0b981a10811039e09b80e703421c7a073c0e708f60e543cc80c7026e0a7c07c84ed1b9616843728e3b0296149c3ed87d082970a7c6fb80f3168104de3cc839501ce210422c40f9905211cc41e40e78f32116423d839519c6039c1ca40f58a2a14641e88dc881d7056447440e788f611fc39e82a1026d02d64138473107501c65838a2303822c3a000c5870aae000418884e8800316f406383830aae07b40388e2b016a06640fd84e50402365c6bd88f9075222e41b1835300021bd407386db0cce1e141de802b05ce299205ac58b0b0e15fc2c4831109dd01c62c38b1b0b8e16ec063855701ea0874038856302960d3402880b50d6e1c9c15180eb0a7503d62e385bb0b0e15fc063855709ca055c07a821b11f20ea47088ce50782029c1a987850e0602146b580e70d6e08ec348851d0c9213f413e87cc81eb017c2c38b1b0502031c6dd85570b0e2c6c0ab805f03da057407c84e507460d8c0cd81ef009a1b6c07386b70c921d9407a80010d2209f41d7857083df0ac473d8784833736ec4d385bb09ca0e8c672819b0aba1b6c4cb899f121e264c0f7898f1cf60b7c545894d0d0e23ba07cc5bb09ca0e8c6728dbb044a17d42f780f90552265c4cf890f11b2264c4a684fd01322e8a154c5f503360a06026822f8c9e1a2a112c2490819066e1c1804d15761d920aecda106a6057402841578aae13942dd808102ae005c4d8838107460d4c0aecdf50d6e1c9c29e878482af04ec2ab84e50332147c2c38b1b018e171c2dd838314da055c6dd819b02ba0b5c0ad84b7100e14bc56484df10721dec5978e6b0b4639b43768afb0d7e204c2548abb1345066e2c385891b420d4c17b80510e4e1adc1928df50a7a27920aec4e51b76020403c807f0b7a0e8c1b1819b044a0574464836901ce1adc36d86490ee61d9434582c51cf1) (ReplayFast.packedGroup 6 0x16142c88087129e2544024801f1536228c4068be7072229745f1405d96e20174569805717d2000c5f683b10202021c25180a917c2294459f80b317c6000c5f68433085608ac5f240b3872216b443340a980062fb42eb89d717e1017602b8be900062fb41d88101010e027c5ea8b7100ba29445f082c5044e25dc112863880bb015c5f4800317da2dc4251809d14b6021c59f86270c7a377c2198a2b02ae07845f240038202015c5f4808716e20d840018be30152296c51580250c061814304806f1b8218fc08b8b6100ba219c3df816515a6127404f8cdb17aa112c16280ff17c202cc154405d83362b4c5b8811716c20484585803b020202ec02e80da822f000c5f180570152296c51586030cea01740808be900f2031408b8e5305e5066e0018be300ae02a452d8a2b0c0619d402e8b7102022fa403c812303f62d845f380c5022e112c6f740a980ba2dc40808079013a2b4c054812302522d845858a5702cf00d44a340a980062f8c02b8be9013a2b4c02e810116e20d84433860d00de02a452882890c622cfc6688b608153015c5f4809d15a6000c5f188670c2618fc0518bd502022dc41b0808711862f8202ec00317c604045b8836100ae2fa4043811f00ba2d8405480a3013a2f54569802b0722219c30986170c7e19ac37b8bf105822f84162822702ce1be425383af17d6053619f8be4815301745b0811f00062f8c0808b7106c2015c5f4808714b628ac01288b10c0618243df8ad300de18fc04f816517aa12741628cdb17c2112c52880a181fe02cc59f405d823e000c5f1810116e20d842c785850b22015c5f4808700f6253c0548a5b145622c46ef8ad3013e028402d805d17aa09046c38bd317ce0eb455940a9823e000c5f18b7100ae2fa404380a3013a2f54569839110ce066c30a86170bee19ac37b8bf105822f8416282d8800702a452d800306962faa001c0a914b6027456980a317aa04045b8836100ae2fa40438079094e053408f812303f62d845f3819b14ae0eb429c827b051a000c2ad8bd2829b02a452d809d15a604045b8836100ae2fa442f86410cd60bdc0a682e905d62f945f3838911050bde02b8be916e204041b0885f0c76370425380a914b6027456980a317aa021c43f805505ee0e241758be686c3050409f8be10553294459f414d813a2b4c08085850b22253c4a88029004e2e6c58580bb19d102a65b8805717d201e40248361167e04fc0548beb094e10b45f2833302ae1824305863f0cd6396c1548be7029a07ee09481fa8553015c5f483ad055107ae4698b60815304040248b7106622f94054809f17aa0d8459f813f00ae2fa41d78087007e0e046ef8ab317a60da40f58be087030124080880d02ae05e44ec436980922dc41988be50152027c5ea805717d20ebc6ed86030692055a1b0c101018239ba17bc10100f607b40fa81f117362f4c0bc80451aa6078a179c44b05e5066e080858f0b0a164403d894f03da07c40cd42f39bde2f9a0cdc24117a5055e52d89f3029b066c5694119894e284a080c10117d601e408c8be5085a03c459f411982322f8c0a6815715a6027c13ec333103504660808beb029a296c0ab8ad316e2015c5f484a7013e2f5408c82f9014228ac305866b164e290c5f88be705da21e4283836082af055c5b84173875a2f9a0abc14d14b6007c0808beb0232015c5f484a710e61814304860b1b8218fc335891916c205cc5f1815707060e2417b415780ae2fa404380791ba601541ec8b0b075a055a0b9c14d14b604045f5801f10e6182c33586051b82015c5f484a7023201e41c888671486374c0b941fb83f62c2a0a6c10117d6046402b8be9010e01e404e8ad316e2129c0a68be3072209f408f812902462c2c5b081fb08a62f9c22583ad0ede37ba13ec09d15a6015c5f4814d17c60e440808beb16e2129c04388670c2e19ac1ef414d829a057619a8be4829b02745698b7102022fac08c805717d205345f1815d07060e245f382eb143e231c2258b61024604f413e80ff015602cc7378b3e84fb18dc3358a0482bb015c5f48b71013a2b4c0808beb00f2220c34b8dc11ba62c2c216815c8447114c5b0414d96e20274569805717d2021c1c8802b11061a6434b867b1b8210b46af82a500aa2cfc2038b0b023e37ea080c11900ae2fa4043814d17ca088c5698b7102022f8c1c8802b0c8e1a5c4e88dc105e6112c31841018696088c0a68be502322dc4054cad314b6007c02b8be9075e021c15880a90c2218cc31e868d0d3209344f9860304fa2f8c08083d912320e0c1c4830b96c20bde20b8be68203015c5f483af010e12742528cdb08960bcc1c4839317ce11845b08123027a058c0808689054e32fa179c08700f2374c02a89fd02e509f61d7839107b5088e08c814d013a02845f1809f0692206a050c09d14b62f9404380250446012c301860b1bbe19ac02b8be916e2027c5ea83af010e253c4a88b0907ba2f9c24e876b16c204f46ed811d15662f845f880a117a5088e04e82f900ae0d6a0a6c33d029a2b4c04e819b813e206a0a6c07d06622f8c02b8be9010e0e440a68bd50146296c1b486ff17e233145f1805717d20e4408c8087129e254428682f317ce0eb41ec849d0211053602b804f049a0cfc054411980ae2fa45f6811909462dc208ccbed02322f940cd8ad316e2015c5f48b99029a)) (q (ReplayFast.packedGroup 6 0xac431e40a1800602840f08b61008612744f986090c7e04ae48c8b708143028459f81511a9902862168be50056047c021849d02560e0c050412b808600ac08f849d0256028602a80a10c2504ae1c580dd9d5a2f9a050c63f0c4e2dc2021c003008604ac5f180a103f6047c06e838307362b4c015818303c109060458b70830727cc04488ac81bb010c0c180a1808602840018241016e362c1218beb069e0a0412780dc850304ac5f180031b16296c0128be7023e0a0456989f301120e2c4564281848202dc7378bed17ce04b45b0846708a21d52121c12b17c6000c6c58a5b004a090c1438ad3000609046c58a5b02562f8c5f382e10c06182433a863f050205640a88bed16e22d846b88517023e0e0c1d24281850e2b4c050824105120a0400180431b1604ac21b835d0786296c5f1811f16e215ac24c8bec851302dc5d2428785022fbc00180a10482362c0958a5b17c62f9c17088af01120e2c08f8db509ae2e6c0208cca8503000c1208d8b14b604ac5f18be705c2010c19c8be5076a0a0456989f30716180c214867517da0dc41e2815911d50a065f3804306722f941da812b17c6000c1208d8b14b60094140811f025a2dc45b0809110e615ac09e860317da1a241e2815904420212140c03b0142332c120c043167e09041a7833915722faa121c87316e1090659f8be7048609045f5424f80822932121c043066e2f941da835114b62fbc0958be308662fb4121811f16e209361e2802517ca000c048813f14223a3446286030ed201bc3448a3f04422f8404282a702aa27ac5b0424380860cdc5f283b506a22fbc0a786030cfe2bac2798769147e2f845b88ddb11f62f52120cb3f00860284215842d17da2f941e2833b048210dc54f8b230f220cb2120ca5b086e2f9c0958be30142047c4578ad3025a2c8c72c85290b6d053e52d89f3103629346dd8ad28257010c1a1832f17d62f940a780a11d65010e5f4804302562faa115c099003e27cc30286091b8218fc02a89f512320e0c185422594b61bc405ec14301321a6434d82811bbe18fc4f989070dde2b4c1288b9b1b762f52002cbef064a296c6d18ddf13e6012c56980051036293436b8769047a38d2021cbe90006078402181fa8153000c1c18391074a2b4a021c04317c62cb4305866b0c1218fc301806f16e2026405080cb023e22c4569812d16c204f40b284a317da39d459f8a250e9a2c2434f404396e2010c05e80a9167d02f61988be5075e0d2c52d8349013204fc2198bed044a1244225813f023e028431a8a25116a2d82021c33117ca0ebc1a5834900862dc404c80a10006037457e80ab017a02dc5b08a35167e10cc5f68491089608ac31a80ff02462b4c76e839d08d108ae52d82258c12187c11089f315a6206c111ce35149907ee05080de83c70ec424f8ada822f10a42168bed1cea2cfa050c0a117d6045c5f4812b90962dc2050c11717d2101c001841d08322f8c0508383025607866c58a5a82af14843b1412b929e254404a8025165a181430586790cd6357c17e830317ca0b74170833d17ce2fbc72486ff09ae2fc45cd88e10a1e25f2050c41d17c6045c5f4840701422f9416f81570336296c012812b1659066e0018d8a82af10745f180a117ca000c1c68391070a0e3c569803b074a2dc408f812d16c2055c0268a5a82af04f404c8b2d0c061824037863f02ca128c5f68e75167e10c465b8a24814310745f18003067e296c596860300de1d141c8838515a62f9c1d28cc316e2047c09680d708962d846fc8e6f027a0282095cc7f0c09045e08b815702562fac001841f07de0c7c1e18ab9167d04ae0f08419033604ac48d41e1822e060e0018182833712444098bec83070f041f74157822e000c1978be5083a2fac2148bed078a0fba095cd2111d1045e08b815717ca0cbc5f1833b14b604ac5b84167906606845474157822e2fac187897508522fb41f0849302b2053e2168b3e822f0e0c203841d17c60d4452d811716e104ae1c18407004a21cc302867905fa0b847518be6822f0244012833700962f9430286791abd04561978be48203037c06d80bd083d031622180de81770d345f740a9816e31aa02ec08f14b2015202cc0030099015e1c886228053000c44f834b17c62d8458581211cde2fb41a8833f17d20eec04c84a301660aac569400380522b4c04e809f17aa000c5f68b7100ae2fa41218bd300b20804406405980522b4c04f8bd500062fb45b8814300ae2fa425183b10202021c03d818303c60a1c5f082c5025500a60018bed16e2015c5f484a30762021c05483d90d2e1a5434d8dc10c7e01744bb80550052007c03b8b9b14b604945ea824f00b1017605d8b0b16e2017403c811f0246088a054c05717d20e440548be28177015c5f4800317da2dc425183b1010e009c09480b317c602a42d680548153017402b8be900fa0e0c1c48d9117cd017600181010b22119402e811f00ae2fa40018bed0762040403c80c5051204545f0828d029e2f4c0548ad3013a027c52d8bd516e22c9425182c50c7e1bba054c10100ba047c1448be1018a01e408a828d17a6000c5f6814f00ae2fa41d8808701522f540518a5b05623b92054c10100ba047c0628079022a0a345e9828917c208b40018bed029e09340f880a914b62dc40948167161502a602b8be900062fb41d881010b1e) (q (ReplayFast.packedGroup 6 0x10c585812900122fac057813d01ba0564095862910a2045c5f1863b092a35b45e5412b8c7a04aa0a7c36300aa010c5858beb025200240a5c429018901565f58be700862c2c52d802100aa078c5f4414580862c2c0a881eb16e1015652d8003078201541f78043161600841c1839b15a6060c02ec12916e101561f38beb08523ab45f2400980862c2c056800900862c2c013814500ba296c0c189f30f8e0e0c30281ed1a720354203805502960694272835e80ab010c585802700aa017452d8e290305052e0f6804f00062034640872e80bb002419a8be917ca00240a28beb00aa0bac02e8b7080ab05145f4808f00862c2c0138be707120154308862901aa010c585802717d22fac5f38389011e015430b866b075a10e41ec414597d2010c58580270296296c0a28be70712060a0a2c14b14b600245f4808f00862c2c013804f0e26060c305866b07060bac0a287a317d9052e1a5800997d22f8c4588a5b00862c2c013800917d6053c0a640ad815a02bc0a5400990ce1844314808f08222144004805680bb0ebc0218b0b004e01741c48be70706023c2538a050d3618fc0b2891902862d844638bec829f0ebc1c8805c828b1bc45b8413b9a1e276a09bc13706a2296a09bc13717ca010c58580910276182431f8145023e04a45698d4508c202a45f641458782000c1f7849d095a05940a18bec8277024402188a1161504de0218b0b06a2296c01080910f560d4452d809100862c2c5b0813d024210dc1eb836302ca125c469411780862c2c09080af17d6045c428824114b504ae0018d890782010c58586330c3604ac5ea893704761f5a095c043161602bc09e863301fe112c0018d8902562fc404b8165026e2fac09d833717c904ee09e83bd023904de24e83c10942124c5f6412b847a09245ea80b717c1045e0218b0b027a217c5f480910a362f8c24a844b11a5037609e8043161602bc06e8a5b0122181c28d863317c603fc225849481bb2cfc21680c586762f9205bc097118502a6219813680b3016419a805917d2296c04a80431616008424e800306660cc402586090c1618fc33580a907ba0eac1d9808517e208f440d40a9893a12cc050c043161605640aa8b3f16e22d84090862680b312745f4804316162f8c02c80a102760cfc52d8b2d012a182431f80a907622fb40aa8b7116c204840b240a997d2296c596860b0cd612740448be70de63b241c18bd50256330a050c05917c612745f4804316162dc404c833f14b62cb404486090c162f9c31f866b01e22cfc313812116c239543788bec81132cb47228a4280b32f8c5f58043161610443a640438086016406280dd17c6045c5f280a1167e02dc0a28be90152053c6fd8a5b011207820a7c9750966056415d4145822e2f9402c814506760ce40a741458006016402183e7074a2b4c304863f01422cfc24e8b71123207ba050c11717ca0164021849d0006051405c8b61033602845f48339029e182431f83e7074a2dc448c8ad28143066c52d8145022e2f9406e8be3129e254405083b311c22fc20a2c059028a2d841118a5b006a036a111cb7101ba2f8c02c8043093a048c304863f12320d9c56941e1974a2b4a0a2c14517da03142158bea828b0374062805911ee107c06f4123804a21ca06ec0dd17ca045e062811717d5037617380dd065e2fa206ec14515a6048c044838307120372095c36f1c7102264f9860b0cd6182431f808900b2010c24e83d907620eb45f68be71ca604ac5b0414580b2261c5f4833514b602540f086991bbe241c5cd8dbb04f9048e02c8043093a000c05b80b9167e2d840a2812315a60e944c3812f17d1078602c898717d2000c1d28043093a02540b9412f873a2f9c1d683350666296c5f7809502e61a54344822104461fea091c0b7167e02e45b08043093a0cd41978a5b17d2090c0918b70818b010c02c80c481430164021849d01522cb472286f280b3010c24e811f01422b4c01d812d16e22d8409e81e117c604bc5f4809902ca18f46ef8b2d00b2296a097c1e117c602845698b71025a2d8409e8043023e12740978a5b004a080604887ab02c904be19d804317ca0f9c1a88beb01422b4c097803b0086253c4a88201043212bc2148bec8403253c4a8842917da084c1a98a3c83c302845698b71025a2d8409e811f00860784197820104570d1c52d4201893a02440b2863d0c7e377c100890717350806382839f129e2544282820104262f545e983bb164907860508ad316e204b45b0813d023e010c24e8be901320594320866b03c22f941d783dc83c30b9c0508ad316e204b45b0813d0086127408f8be901320594320866b0c7a377c0248907173605cc131827c82e70e0c1ce817307b10286021811f093a02845f1819b14b62dc40f08be9011227cc115860917da18fc63c41e183c22d845b8819b14b602845f18043049e0d0c5f5424f8112047c24e800313e618143048dc10c7e05946b8814117da2f841e288dd111e2f4c4738bd483c32dc40cd8a5b008612740f089188487051400f8089030627cc1c183890c06182c5f3806f0cd628942258d9107560f72120c34717c507ee1a38be88143090408f8043093a02845f581fb167e090c1a8833f17d22f941d780b28487047c24e8a5b16e2078431341fb8086047c24e8003016e39bc5f68d8b14b62dc40a1831883c3) (ReplayFast.packedGroup 6 0x1044017830105fa135c1c18263173501760038be7028208d40368a5b05c2010c5858411005e36a4484867b0c720bf41c1838b15a600cc47e811f016e2f54652805c80db02446a5812280d32fb4034815b00060f144f38007110e358a034c05917d6010c5858be9094e01a452d802115b501a602c8beb17d22fb40038be700862c2c0348be500da2f8c1c2819b00dd01b602c8beb17d2000c5f6888717e201a45f2800717ce0b9403680ba80df0e14152406d93a6368c34c8a0480d3000c4438bf102b6001c5f383cf13ce017629e8bd280b301645f6400980862c2c094800880b301a402e8043161601a45f1802f000e2f9c02c8be505ca0ed424e84ad08922fa404c838501120f6452d869906aa368c33d8bef0d02055c17f4069800e2f9c02c8be505ca0ed40218b0b00060d0c1a5834917d2296c5f780990042012c00286030c6619fc1938769110e2f840a08ddb1dca2f4c70e815502b22d8459f81210c361994508405d800e2f9c02c8be5076a010c585800317c601741e28351069e296c5f78091118a3a343b4860303321a24110808502aa05645b08b3f0242093202ecbe3000e2f9c02c8be517d202641c2805d06aa296c5968adf0c1501765f1800717ce2fa41c2809917ca2fbc02e8b6102aa191c34c86971b4627443408def0ed2112c20a405d800e2f9c5f483850132010c585802f05ca0ed400180af02420024569806915ea1bfc02e8bd517e22e6c11e88871b2a2f8433b88df0bd22f4c0b681fd03c901a6090813d015e0e1404c802f05ca1a6434b869b0cf617c46b6863f05fe130407f83f909aa05942528cb480bb001c5f3838500062bd437f8bd517e208f47124059800e2f9c1988be3066e2fa404c833f14b62cb4305866b161101566d88490800f010c585800716e20164569812900120cdc02c8ad316e2010c5858129001201545f1802f000e04dc1c183510306296a02ccb7100da2fb40a1805907362fa4036805d023e01641cd8be916e201b45f684a3076201a45f280990706001c1ec833f017a296a036c06917ca2dc400380431616395419f8b6114b6234c2258ce480bb2dc404c8bed00ba128c0b2406996e201641cd8be9070601bc5b0813d00ea02b4036806900060884042815b17c208b41138bd503fa202c0f240ad80862dc40378b61027a01b4034805907362fa41c1805500062854099829b00ea0884042815b17c208d41168cb317e101d61d7870a80df01a4036815508c2126a036c05907362fa45b8809900862c2c5f6805d0286128c0b2812101522d82034c05907362fa45b8809900862c2c1e5837317da01740a184a302ca047c0908b61086639fc59f405996e201645f4809900da0f2c034406d80ea2dc40038043161601b45f28cc31b0e112c19f8b6111a6296a036c075008601bc52d88fd00da0bc4230826e80df01645f483af00aa2f8c16f807509022dc404c8043161600bc1b18b2d118a180c03780ad093a12943b58b61015e04f409080ff0bd2324c1fc84c51a0502b602c8be900aa2f8c59686090c7e0ebc03a8b710132010c58580030142021411080ad16c211841be40ad827a048453e407596e201645f4809900d32fb40a184a300ba059408f88fd0449017602a8be3000e18f46ef8b2d14b6053402a8be30c7a377c5968a5b17da2dc40038043015210cc014c029167d01665b88007066e04da02ac04316160154569805900ba002202cc343000d0156175800700862c2c001839d007e01ac08f805514b600841a18be9012a012c3028d3900d20c8c203805880d3001c1a48003073a33c4647807500d200fc001839d00d60f2c0858ed480d30e7435d4059815a035202ac34b000f01540958007066a2f8a003c059023e04ac17683c9017e2d840038bed0292010c58580af022e2b4c5f588510c4a01bc07f844b06f20e6c5f4853716e10166095811715a60154019800717da02fc5b08beb00862c2c001806b07360e742138be917c6127c208813b0882167c02c80690e2d04ee0218b0b015e1aac69c806910a104ae0038bed01bb053c5f54055800e2fb41b18054800f010c58580bf16c2001c034c12116e1001e08b8ad301ba001c0338043161606945f5400780862c2c5f5811715a603741ce8be3082200bc1cd8be9070602fc5b080af000604ac034811f10a218b433e830309a2067c021811715a603741ce8be300062c2c05f8b61015e0e0c1cd8be9025601a408f8beb10a2001c3048b2d14b600bc208862d0cfa0a945f283031736135c1a08bee8257010c5858beb082200bc019803d14b62e6c59686050cf2064c18140dd81ba004c3d140dd9c862f8c08b8ad3000601ac08f8b7100862c2c5f580bf16c202bc4288629027a14dc5f4812b02b2037205fcbeb02762fb405f8b3f085a39545f240bf82762fb405f8e6e833719ec34c8882827704ec5f48beb093e066c5b881430132059458e8640834b0e745f1842708221dfa0cdc11715a60d8c09d8be900aa2fac24f83b100862c2c08f88fd07060e745f1802f0822066c1ec86990cf61ab418181a10881066e09d8be901322dc209dc11715a604ec5f6839b07822fac1bd82ed029f10a45f2413b88c20ada08bcbeb00862c2c027802716e2022c094814f00122fb408b8b6108c212545f1841102762cfc565849d0ed504ee230813b1ab1045e5b8814f17da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9a0b1c5e303d21e4c4c5866301960fc42c185890b621f8c28f815d04da196432986c70bf2130c26d875c82bb063c0c987b482af0aac70a8c950269054619c8bc8829f34ec0f38ab0829b178c63e414b8a46074a07fc52f01fe16c20a4c1930e81051e64b8e5711960a5a0a2c8cb0f05050e52488cb156104f674583a113021ef46ff84ea8277067c48281bd13dd04de10f86d9042904564008bbb0741033620f80b4817b02f43bb8760817b1ddc0d780051196190c1694059987e10dc3f08059022a062427685a30dca19546ad8d3680b31d7c2a5865f0fc2016421b84ed065501660d08059026e1e7402c843709da0bd405e846f101d02f606684ed00b2168c37286c5086e02f437140cd80b213b4066875080b31d1c237846d0ffe04ec2768059081e31d202cc3e3097e04f42df84ed0286168c02c8cb10dca0be40c486d10db9050e27687070f5104f60d0813d086e10ec0a18471103a11c43bc81211069050e3bf877902421e3209ec43709da0cac0d0892f027710ec09d848d100e20aa09dc13707ce16fc21b855f098602c44a9848d0902233c1b18540826f02d421b84ed026e25d417c831518ea36e209bc43d086e02d4276874f08de168c39f86e5173e262a099c2530f6104be3ae87670e3104b6096812f16de07345ba412f838606fc5bd412d96d22d9c0e38b6c82571014156870d037e09ca094cd250099048618d81d515520104080411781522472080c101084d045655482328207154c32b40ff8b023092057c5e1015d039e31080e681bb382c52940db862a24ea06ac0c101dd031623688d4817f16f471740898aee046c2e285c70b8629ac0ce820b17ba054c2dd8e190346022461840bd8a9608c2000c5c3000102ee15687f2805f065c25f854f03ae09a414186df0cb2194c017856f0d9e373c0fc81f70a86151413f808d024e0e2c11a83b9028e36ca05bc30f07ce3544221877515d20fec23e8d2e815f178c3e040a18ca6328c32c86c719fa02843ab40ad91e632ec10c89c8815302a42238762815310dc0d0875f09da1684372865504d634d40c480cb12ad028652087328133070c5044097959e2b5c0e08a0e81130824000884680eb302c5dc4073963e29da037c769157901b63f3829680cb0a6410f860f00ca077c00d406b8bf2134c20940699c260c7c212405d9c26366a02cc4ed18e9010e01d80b9025a036a014c1af0009009e54181c5183d00866988a828013174c2e588f508e9001e3d68b97172900165b88003804e00845f484a30132001c5f383b700862c2c0028be500062f8c01782e1070a02241ec8a5b0d320cfc33d8d4f17d5000e0028be500420024569802717d2128c0a180431616000c19a8a5b00b204bc7844005804e00a45f1800500d100a60038be7004e00845f484a3011200a452d400580420024569802717d2128c04c814300060d2c1a480050c7a1a6405681648043009c0a1800717ce010c585802117c600bc02e806b06a20cdc52d8be50122012c6ef8afe80d72fac0038be700422f8c01383b702860174036814b14b50176013805d00d6296a014c027008610a4054843300522faa035c33b06a20372034c42917d50176039822100422f8c0038be7004e0edc0358be5118a10a42198beb167e0d3c02e806917de2f54081876880d7000c19b83c317d610ac59f808500d3001c5f381511bca051202ec003044e08a45f081ad17e1008602e8b6100d20544115800717ce009c0218b0b00060084048804b0c0619fc11f8221010a0f1c1e18bf117ca15845754069804e2cfc219811480bb009c0038be700862c2c22888d3045501660108200804f001c5f38027076a0eb45f28be900b20cbc5f1405980b2001c5f3802717d6010c585805d14b6008443986050cf21044170836505f901760038be7004e0ed45f283ad00e9009e0138bf100d22f840a0805917d62fb40218b0b000601ac52d8021012221cc05e86050c12089c1168dc10c7e2f5470e805d0142055456984a716c207f45f481210a361c145f1406b804e2fc40348be100b22fac5f6800717ce010c585800300de01ac113822d17aa38742f6815517362d840578121012e0d4c1a38bef17c6135c1708851060219f4316409780862c2c5f6802717e2000c0348be100de01ac1168e1d02aa2d8409080af02b22cfc0a0805917d62fa429b842d02ba2f8a037cbed07a601645f580431616253c4a880990116025c5f48ad317aa00cc0818353043205545f788db068e2c345cd84f117c6320c26b898b08221d22035cbed004e2fc41e9806917c2050402c8beb00862c2c0018da913821a2433d8dc10c720174569803300de047c090806b16c20e0c0aa8085047a2f541628169094e2fa419d834717ca0a945f1406f828227046e086890c7201745698da90cf602dc42f8bd517d20d4c1a38bef00de2f8a02ec14100862c2c0948009120202dc0b181ed17aa0b0c12d402780d22f840a08043161608d402e8be301762b4c013808b001202f411540bb80d22f8411a814100862c2c05d8a5b0042024405ecd4b10e502ee02e8be300d22f8411a805917d607ec0a080030132129c54588590cd602b608f81731db901d619d8be880bb01645f5806917c2050411a806d14b6017404c808b012e2fa45698bd506a62fbc03786770cfe30a4062406f800e2f9c17080431616) (ReplayFast.packedGroup 6 0x61c6c98a48805700fc14f85e30056012420f84e709ca20bc2d84049805600fc2f185830b1216c427186c2805700fc14f805d023e101c005802f0bc61654707819f100201244ba841f084e0dfc2c185890f6e240c2d886c3042205b40bb820d00a61f640ab8353068231f416b807d19b609ec42a8813144e00ac5c388e307723232015c06d011601ac015805713da3032036cc8715ce015c6384053805e178c4ba837f083e160c2d8800b18fa014c0cc8339065a0eac409803f080e01b4038808d1526300c0e28c2c811b047c02b407195aa28340e28ad880db2a245fb81c51845015e04780b300ae0b845c640538bc600fc20f84270f6e05b42c4829f0d8625d40f6805d023e002c16b8af7172609ec248806d00e2289c54b805301172d5c2168c6c80a70234015805313da18445bb8a691bbe048a038c00b102501b62488813152e01ae55f842d15c9012605e8801033e00fc14f805d0bc6165402281a302f601242d5834d066603e44028211027101262f18801005e011463e81a302ea05dc01f819f053e002c2d88455105e1084106804900d633043f2406b8aca01ac1bf806d102617ca036c813124101ae48d83991b0901262f1803f0b2a067c400802f008a31f42d8857f0aca115421080cb053e20bc1068211034605d40c4805d001601243ec8335068e01f4084837b08c601ac4098a2717f2071c56a8bff18060e243a1406b8016001c322883e807f01ac0c4803f0f4a01b417c804500e2147c2728e0f033e068c14e808b00160284134408b82f205dc4088cec80e301ac03685e30b6211542bf842110ea1b8436a84e71d2501b603581e90dc2109a035c03f0f4a002c01785e3058601ac40984271c260af4038808b03d2064c409806d07f21d42045cb3b179a2f0c5b58a55085a024409f8025178e046463e8151074101b60a4819319721d42035c00b005e02f401f87a50bc61654036808b059e0b2c05683171a2a02fc03580d501960b442a4846b19ad035603685e3005e022c05683171a2a00fc3d2814d03d2002c06a878101e6204c17c846b01fe1acc07286590d8e115c3a884dd0ea503fe67f80e59cba1d7a06ac7190e2a1c6c061c3f9097902fe4e78e1301aa0a443c080bf0e22299a05fc487158d02b663e8642811700fc2f180c3011631f42f180971196051c4688099855e1cd204bc1650b36142c2d8408b818601b452483330e6101b62f18a29066a0d1c1a6853318fa07a403d80a3037604b40dd803f001629bc036875b094211da038c035020101b65258b3908662f1201fc00b007e0fec248403f807e00bc20f818d0016124201fc8f715323a44210400b856a00bc05f806d0016062403881150a3e00fa038c5e3096a12e405f800b033e0a743ef8e93041a0b5c0ad8f07056a382c2ca802f042601b44ba848f0da5002e05f800b0a3e29bc01fc6c90ebd002e03680bf0116002c2f184b907da12d43ef80bd01fe0ad401785950b620e842c1803f08420c5c04b873100e20b2c05683a4812f051443a81b880e3291c072809700e2281c0e48acc80e3073c04c403f8bc603fc0178323130200fc038406d817e002c2f184b509720fb426580ff056a00bc02482ab1bc21f640268353147232ac008800f0b6206e42c2813d1c0a052c0368193025d01b61f68ebf02aa179c036413d8f3e29bc0a540bf8bc612e41f680bf1d52040e3ec8816817f178c25a87df0a5e022c05e82b50b2a0e840818e0b09ce02fc16482d10e6a0abc4b14103805e178c25c83ed096a1f7c67c852f01160ad41d08cf10b6216040f489670a92040c09e80de820700bc655892f0e3a335a045c00b0bc612e41f68013009a022c297830706b9022e2f184b907da02f4009804d056a00640dc800b096a1f7c07f859510021cc4168821901160c1474580708117004c2f184b907da02f402680ff00160ad400c81b910021cc42ca84b50fbe0b4410c808b057a045c745408b8bc603fc2138071995629bc081400b8bc612e425a87df017a0ad424e85950586063c0b2833906760cbc00b801305de35446cc81911002292452382cb05a20864655871d0016282c038808b028205a431e8ddf0e2628640e18a168323178c25c832f031e12d43ef8cf91a36205a0c7c2b50bc6066419683e512a505960dd80831ae9052e58085fb1afe06bc0a5416398fa0512081c71d160100be125802e81ff3ad425a40f98ee21a0c2168702805f178c07c802f01fe067a017c5e318fa03e40b18165005e02f432182cb14de3b2c078818f177e2e841388b38805f178c0b28c7d01f200bc0cb816314de040c0c7c75b04d210e432c87490e4a06443a541658aaa14bc4b341038206063c3878b11039a2c84297816482071c7458140f99082156414e802f032e058c2f187e3105e124400085b101f2040c336868f032635fa081c55905560d3455340f99002383c077806b05560d341d3406b8ee61dc42158682805f065c4e3816301f20a7c02e85950bc622ec0cb80b5033629bc39a82690ca6196c352802f07e6040c394872b087201ac364410382061d7a017c749005e1c920cdc19f02ca2c0c5808aed08562c141e7819905de0bb402a4199879e21e429686e8832f058c06f80f91d16065c06581650d6a02d432b41978bc616545ad884100ce22cc556418381be05ce1558ac082cb063c0c987af1366)) (q (ReplayFast.packedGroup 6 0x226c01589270b2e16543308397070602544c88b13133233dc29e8970812b02543408da30d32191a027c02f134a267401589270b2e17442ca85cf009e087c330839707062ebc73e8096805700bc2cb859501561864005819f1322007444d81ed0055015e01785970ba2173c09d802f00ae02f443040ab808a186202bc1d1005e165c2e885cf039a04ec42b40238156008c0e88057004600bc05ec1cf124d02ae011802f10c2015c0e688568063165c2bc85750b2a144c0ca402380460d3c44080570295008e02b85950af6008c1e083c507ca118c018805910662b4449f403180ae00c2011c057004600c60b1893c80470474011805701ee04b40a58345006202ac05e86030cfe04dc01781cb024707044a540ab80ae008c08e80f7025a052c1a28031015605f46a340ab8156180c05ec12310e600bc0e5890c815709141a2867f026e02ac4bc897b08520b7c4c1832702b60ef465480bd131104de49a893105be10a4193893f077a050c4a240ab805e05c40e5899513220b7c2f4842d0156367c46b412d823a015c017812c81ef047402b802f01ee04b619c814f134903de096835d00ae250c279802315a20f9c07b89f910aa051a096c4f30259047602b8857005e2184685805710ae00bc2cb85d10b2a173c08e83e71cfa085c09b411d80ae215c568887a8047008c08e834f11010476011802f023a0d3c0a4411d8046015c1a789428047015c091815702a213cc017802310c222044348871068a21b416f81bf10b6142444283bd064e368c01788610282047442941418282214a011c157005e008c0e589948047008c1a2814c804705440ab802f06ba008c0e589908047008c279802f05be072c0e0894b0a1226a41de83270d0e182c439890c82c700bc43d81cb1341055e02b83391102052e0a5894282a300bc09689a51102015c0a7c1cb128504b62cb85950a6100c6096886d0062215a0a6c881029700bc0a4c1cb1349051e4f189de828b00bc0e481c710c1050e2e4824902b61aa405e413f8b2a1664426413d805e165c2e885cf027705d473e80939a32067a02bc59504ee024c4d68045005e165c2e885990b9e067c40088ff06460e7c02b4093805e165c2ca898d10ca04ec4de8531067213cc4d78093038a0012049c02f131a024c12389bf077a231209dc02f03a2263209bc7fd0cc104b60128023126100be017812d025f165413b859714de24aa096c5d10b322f7c637402f8b32037c2e885c90b2a173c0968277005d04b62cc871c8253165413b41238b2a09dc49541198a32065205fc0bf0b81045613a87d480eb01d45de41039d9a305a07fc29f0dce239207cc3211221039611e867081ab153c22640d3890e04aa064cb79148902fe15686730cba17fc1638269037e33ba05ec3d3035500062ab8001080102ce40181aa815b14bc1888dc70b0216da050c3130369025e04b81f303ea25c204bc92303e2249a001c29d0bc635746b0858100060b6c04b81251656014a04bcd6100060a742f182db0ec2190c00284f90392159454140039ac2178c14e82db0c862e1400181af1ac21d82048cc6109f63122047c3c5147502360338caa811702a44c5407185420874036c9ef027101ae224800680bb39ec00240579cd2087a024c77d034500fe6098c33058a2dfa017c8bf11821752015caf311e1001e2f18c7d000d002e0ba8b28800f00fc015800b000e014c035807b021206ec3ad84870ec21d340d789c4800f0174017800b00920f5c01f800700d6015a003c109000e1d6a035c5330205012602e802b007e28a400585e3009201ac0368c8916b210ac2168c8b18f606640848ebc80db0d1c052810280d71d8405a875b0e9a0fcc21c8487135612a427a86bf0ae5012602480538ec2148c3af404980ba00ac005802f00a601243ae874b0e86064c17d8439179e31cc4008bba80bb00bc28f852f00ad00fe01f852f005e00fc28f80578ec201263af8e050091014e3ac87dd0eae01264dd86cb0cba397201fc02b001600bc2f185b10b06012402b8115149200fc12b805d1982320c2b483c107861d6c0298d1308c6204a02ec5e3005e002c015804900ae04543f283290eb501262f1800b005e012402bc09703760b341af4049805e002c02b803f00ba178c2d8802b149204ec68d890514360e840778d6502da01ac19782cd198225ac52f85690e9a014c0b580491d5e034c0678b6513ba27ca035ca491a360e841af889d1c921d3403e843919e2256c5b28d8102d500fe78f803e80bb002c3ad40578bc616c42bf85571d25014e21c874b090e2fe2024ca85146100fe641889c8057178c63e802b007e012420f842701b2381c2f181451b4a002c2ee802b007e012420f842701b20a7c70385e3028a36942c486c3029e07fc103813705ad012602485e302c600fa024c0bd00920d342d5851f05f200ac01f829f00ba002c01785e30b2a0ccc07c87310d860b2c27087d30196036420d8305123a061440f80a104d50126015803f053e178c2d884550b0a16042cd882f08422a6402482ab1c6e0c140648af7028a2064094828b030d012601f802b0bc616c42cd84550842035c54c83050092050c01f85e308aa2a6414f85b1105e16042c2802b001600bc05680a707de3c7c40c81ff030d012601f85e3053e16c4417859b0b021614015889d06be020c03e801b012e) (ReplayFast.packedGroup 6 0x16c14f820b011204d202dc5bb03da1b6c1138d7d00b60df413783ab01f6194202dc5bb0b7a00940338d671d1e01b2018c0310b7616f400080ff0596348c117805b0db617ac44387730b76270c28f8a81151d00c6063803100a20b2c691822f0db617ac2b2852b138500c62dd818b1d5a3b541ad852f04ed00062f280310bbe031c67c855700d601a453a82330f360002034c03101b633e405582ab041601a2018c5e500620aac3498cab1bc200d43154031806201ac69940699392179414f868b0c9e069c36d805b0bd603944438df31a0100c6035803104ae01a42bf85870c5e023c05e8d0114660cdc6f98512817b16ec1378422811f1f7c4fd406984ae096414f8069041e04d405e88f3011e27ea05ec25904ae0a7c034820f026a02f43aa80f3041a01ac018843708860e5c422882d06d6205205ec10706ee32a422f8d00816f13b42ec40ab854231ba011c0230301025e0118cba812b008c45d4093804628ba046c02316b5022e0118ce880d3008c66c405980460612027c02319a900ee01185d48057008c2c940258f3a0094223800700560c3c444849103d2024c046402b804a111c003830f005609d470b402b804a37346bb83ff088e21d43e78b5e804b00943b1802b09da00ec21b85a10dca195474481d4805700ac3b181a1004a02541908db90eaa0c3c0b385a512221b942a480aa80771554012830f083e262c080858d1b0500ae01585cb0ee900ae54a8a870076110c48b80258f3a022c0158095092201640b38025009d0166011809509220164065830f00d2201c2aa8809097625242ce88ed04ee1f640bc842f0b2610641718a9d1b7a20cc3c48063969a10b46244025812a059c2488277004a15640cf8bb91bae1982012c30f00d209dc5a68c410586036408f88ed009a29fc0128a111705013e15c804e80b3036408b404f84f21f2461c402b812a00ac3ce804f061e05fc3d98096809f00ac3ce805900560c3c3ce817f012a02dc18e80d901ae2abc1a7848501fa02f40278062817b36b40d18d8e816f0c3c0bf8019012f0e9c02cc06701f900ae04a830f00b2110c54a802b1aa20a140d483ff0f9d016604a80970a9215543b181a100b203e204bc76303420c3c04a875500b213b42d086e50d6202dc1908a8f012d02de054812081571ac404bcdb90eae1af41eb83a306c6324a04ac0a912fd024e1848aac811b067c12e881314de1c8c5d6402d83262a92006c5a10dd61b3437286d101a21e3c7538dbd098606c42af8501171200b4067840b09fe329c0b783f707ea17c448a800d0c96153c0ed85468063008c2f2829d0ab200c40468b5b00ce30f450e8dd114d6068c711405d8466015e0c484ed1d4d013e14d81048063008c42e402f8026339a015c0b71529008e2cc80230b2a2132011c02b004616541aa8277137100ae0178031134227dc02b803113ee00ac01185970af215d42ca8e7b197900c601185970af217442e7834b00623a14027819e8063008c1a5835100ba00ac011833f0061017601182ab128627544f8802f134a17442e783a9043e22ac1c881f50f41015e0e6893c809f05dc4c240458556087a015c129004601140278057067e26f4017898d0046165c2bc85750b2a0654015851880af013c4de802f131a008c4dc8ad1038e0174495404f804616542cc8355164626e2022c0450aba008c2e48595009e26f41aa84b1090217643b1404f805e263401185970b2a013c1a589ad038e001473d892b09ae13b4422404f808a172425c40458046165c2bc85750b2a0d4c19d89bd0232008c1a989bd005e2634015ce7b039a24aa011c045009e00ac0118057012a024c09488648127173c01785d10b2e067c68c8011043620047078c9903a207144b0896909e6165c2ca85990126255459686030c1619fc335868112b2141c19e896d12ca1bdc5938059105a176c42240938b2e16641998b13177625644ae80671dce038c3438093116d025601781291319024e30588a0808b008c0178597025e067c0bb8e5f03da23fc0228093133a218444d80951321024e097817711fe01142cb819f03da397c0158023012607144b0889512aa02561c88bae8127008c0978e5f02ee23fc022801d0b2e067c0f6804f0056165443b885b109221b40a288f10722220430b88a50cd621c437b85071109015e02b809310ae071448f40938396342a02bc02f10c2048c493404f805600bc2cb85950a62065444089a5038a25a2015c02f0b2e16540158531032a325c44089a5029e00bc2cb85d10b9e05d4049402b8b2e025c027819f0056057442b402b80ae025c027802b012a165c0cf80ab0a12053a055c597033e15e42ba85130692072c09f893c812b165c04b804f033e00ac011835b0a1202540178023193213cc05581cb128902ae1d981cb126a231449840978056015c2858881039604f44a1404f83da00ac02b84f30046165c2ca804f11021424442809701560d2442b887b03260164422409790ee08a4438809b10da0d643408ba3086e1a146d185f70d32095437b8b270a9a0e34244815f0955013e015804f039604f449a404f8046013c04a83af005e008c64c84f3025223144d640958b2a09dc4da404f805e17442e780ab1c7d00ae02b8023005e17442e789a5133a142c4ca802b1c7e00bc01184f300ae21844d2850b132a14244d4899d009e))) (q (q (ReplayFast.packedGroup 6 0x12c2082c1330081040e2e6818281cb0cb43f580e48003000408240c38002030a07ec00103b100c60008030815b00040b0400d815a0032057c0af001902ee00080ba81f700041f540f980022aaa07bc001128103d60008a7081e7000439b40e9800238e2071c5a70019037e000880281b700043e140d980021f1206bc0010f2d03560008e46819f000430040cb80021c2205bce83001902ce2dc800c81431e4400640978892003204accc90019023e2f0800c811b16a4006408b8b360032044c001057101b600087f680d7000415f406580021cea030c0010ff1016e296800c80a7000412e40518b660032027c5b70019010e2da800c808300043fa403d8002225a011c2a1011a04e401d80611395007600080b2802b3a04006400f801a003c5da80150a5e29ba00acc590002003c5da81cd039e070c60b8a7b1c5a0012007c00d001e14b43c88c59002a0cfc53d81d10392305c7068004802b003429680e7002a39ec6694015801a14b407388011c1e31642cd89b7000a14640e4858d011629ea007c00f139e003400a8c590a5e20045a5801d004610ac62a4023867a10cc622401d801a31642978c5710f2311421880b6802b000400789cf1c1600140e38c171c720fac3c3400f801a014402181ed0532003c297875f03262ed467681a3006e007401e804114f62b8407c8e4e801f003c00a802318b2014414c8295192e00140e381c3182e380c5da402398b2163c02187ed00a5005600682b50a5a013c00a859100d2031c6f38022802b00342cd852d056a013c02180511b3a0a5400a858d1cfa03d2007c00d00a2099c00782b50086013c6ce8097002b01a406783cb0355003e000801503720144133800f0086367414a860103ba09840268102805b003415084c705e2111c01685b680a300040748ab6809f122c07d404380021c8c55a40198032354c0ef845a805f000413a402d801a016c20f802f0542035c01685cb0b52013c04484e519be010a027c05b005e0a8404780d9009e010c02c891c808700040ec821d018e010c034402d8002016c20f802f011e032c22e808d005a0c1403280f301ed00be000800d00b61784222841f061a0452016c001016201b406380e301b5001e000871d022d000606a800d00d6003414f8007000216bc017811d0bc602d4050892900a21ad404a802d0cad025600680a100a2178c04a875b0e6a27a439640a18e8a04743a6875b01be1d7c0c980a081bf047405a80df0e5a113c37d40df801a000400385af005e178c700402d823a00b2000c00101ab047438e800d01be0fcc0038437023a035405a86a681bf04743a640d18b22033a05bc761097a1d7a04fc487107d0026297800c800715b4663806f15ba1d0a000c00d0002000c14f85e305aa0b6c11d825f013e2392000c00d00060a7c2f1800100122392001c00d000e03f414f85e305b6000c1a7833d05aa054c670806b023a037c0588a8d0b7a222c05b80090aca04e41ea8e8b01a103f600680df00d603f206fc00d0bc60a7c16a86b905b502de00685e3053e0b5416d823b05460144035809501be03cc12f80b7019619a439a40df801a0a7c2f182d505b608ec3578051801a178c000808c807306bc2fd402f801a001c0478449151a047c0068121023615fc6ae85c5023a037c003858706a20d2c15584e907521c840178d731a4e35a42b38038805f003404785c70bc6014416b802f01a104862e3811d02e60034047800708922a3408fc48b0ee504760068447000d04660588d40822f298452740e7801a166c2d985cb0f22132445e83310a32039c73b4113800a350c6d7842b1691044624184391cd6318a086c5d71835042e516842d14f1041e53b8bb103963042082c5230f85040611b812a81871fc406187f281ff00340038a6116b903ee5468c5681cb0ff420f40c780fe343205bc29f1041021668c81750c1d019607280ce80bf0a6410f806500be02dc04b8085018e033a07ccae116c6049c58b40f78e6a03a433440e58f4601a2071c20715ed02263f489250111036e14d87ef05250356035800c80130b6c01d809f041e0022068c44b06fd033e2348754818f0dcc3aa40c582221d5205ec3750ea902de0898754816304343aa409788061d52047c5bb0ea9008e2c5802281130acc20f404f809e0122036ce1b0ea90036006876280d311943aa406782161d5202ec55f1085016e1fd875480af39f40dc88cb15e100c63dc82530ff100366eb800d004a0172006cdd7001a00c42ab805714e900c602d806d00b602d42768e210b461b9471d854f0a6a1e52006c05b016a13b4018800d195a3882006c0690706016c6eb84ed018e019c2d186e50caa0032018c4ed0b461bac36684d8801b13b4006843f006101b627685a30dca195407e80b501aa1b02033c4ed0b461bac3668e6b154220aa02dc4ed0b461b9432a826b00b6375c0658d370e39016e034811f1bae031c02d8755004a233c40383630916019a034c4ed0bf9019e27685a30dca1ac405b80c51cd5016e6eb85bb09da168c37286550aaa02c404b8ed90ed900c669f878a800300c42e2829f0002087c15580310b8a0a7c00082171c7a223436d400180620a7c02d800100ce0aac05e87730b76204a02dc5c50b7a388c5358134806300c409285bb0b8616f414f82d7055603fa018c42f053e0b0c018864900a2) (ReplayFast.packedGroup 6 0x3ac5dc4001810602840068095009e17342c28001064a10a40098005002a0f1400e88e90d4205640154015801e028400580910062306a009c083000210a421680a1037639440638b4c8003013c2c280950b9a172c050800b002a00c400981bb0372232c0b28e31104a031c577811718d200046254013802a001400981c71895004e00780130019005600780a1001a304c0b280138676206a007c00b00a500360508015001e005c00580530106004c004800d012a013c1af801f007e172c2c0847906c610a473d856500de00c40258c1a8027005c009800b033e014c00c819317722e9c063811b006206ec5a9401981ee1c3403640178016014c0b28017065a346c51e83411019005e1e883cf01be05940058053002e002404a804f0b96160427483351035005e041800b033e01d406b87af055a127c61c40138016067c041849f0f5e10a45d9400b801600640098017010203d4076880d1036002470740178036004c4e780190016028407780f1002e030403f80e9065a36742b6800500e6008406c401b9bc6004e00c80a10016004c06f803d000a27fc016832d021607145c7401380d60064050800b004a009c1968013011e02cc02180090b0a2004501809908b6203401980470035004e01280a1004e0cb400980170fd603940058005007203a424c8bf50106038458a8411035e1d2a01cc0250142009c1968019001600b640d880d00122002013c0250032002c07a83c3079e003c4cd8027000a213c039849f01e5009e1e783c30229009600c800b000a009401c802d1336009c085402d805a00e400580a1005600641e58045151a00ec08c80b101a100ee002803b0191011614c842f011e010c2c2845b016e002c022402d8072002c050802b05320064217802d011e010c2c2845b016e0116101880c805b00e400580a100560a6400280250032020c085802702122a343508499021e16140aa80c9005a00ee01080ac804f009c0e2810c8073002c050802b000a009400c80e901ea00cc49b845b0b0a010c04780830932042c02781c1001201d4105801a806703d4074807b014e003c019808f0d5100ce041849900ba03ca00dc0f501d20064217800b000a028449b810f08b616442c282650086172c04780f9009212640498b1500e200e200cc0a10016006407480f5014603ec49b82ab003600cc015845b0b0a0994021804f01f200245a840338556006405180f501421fac1a0833b012a021c07c402b800a01e4012cb47186610b461b401b8556006405180f501d203ec05080d50016001437e89cf01da04c45108017021e1c441968c3b0f1d006600c808f00c60d4c25c401980c6002400580050142009405a80190aa2015200cc063069a0d4c03b80630ab20114012808306a60d341a080090032002c050803300360164102806b00560774044803b0222030c0898100807716f42ac8069074600ec06280bd00bd0226546801d07461dac05e8d6e8057020c044802a80d702842b2405d894e127c5c140598ab2020c05082170532159404480a100570174052401b80660114012808300c60d4c007834d0012006400586fd139e006c2c2808d00560a540448a37036e01ac065402b8afe1564102803a8037156405080430b86183c1d1805913c2006c267802a8037020c0608a51003603b405e815917ea2c5420881111045011600c85830086172c2e68044804b020c031834d06820064050800b004a107c213803f0dfa00d46ab80890aca0172031c019001628f200cc03710c6028400c8095010e0cd40598083009e16143dd8a290a7e033c08488d1015e29cc03140878166013c2c08583012a172c0c480a106ae13a40668e4906da381432b4019806e00240d181770032172c2e68984803300dc00c804c80f306bc06c40778ab20ea200cc34d0086160c20f80091c1e0d4c1a0807900fa027407680ab0972126407f400b80ee39f404380190116038c021800b0c1d006603b80871cfa06e44658e0b02ca38c472880110c1e006404a80a500ba2edc04d8c36814b2ecc619809b8326002406d405d813602945d8819300b902962af80d8813710b45a7408781d203d46e140779cfa037404580e30086172c2e681b3010901ae2538b7d08222be202ac64d017e01b2010c005004e008427e8daa80970424027858300aa0f3c3dd401f807e02840418077013602ec66082cd0a22314408f8d8912de257c04380a515c629fc08e801f0096180c6ed806b187102ee04180a1007e01dc05d811f0236314c1e58499085a05645a7411f8aca318a05dc03f00ee003c05d811d81062e0c5c083cb093205642168b308177028404184a71cd9026e60a8c1b079612640ac8b8a80ef00fc2148082807f00fc00780a119823124041807709422dfa03bc2cd0ad239b4626403f810600fc2538b7e807f2dfc609804104a2026c01f8077003a312203bc3b100ee39c2041c0830143016c050409f93fe382c5314083810604ac04f405d8012017204fc08318b6046c62f855f00c1020e04f808318ba02ec310853f01aa27fc3ec8aa28177120405d8d431196266a05dc481010631740b280bb01be266a05dc32d00120d0440088908107020c2b28c5f09ee13e46238d750009020e04180f5037630640e38004815f0a8c2e680af01760a3c64b806e8237031c4b94117989a175c6194115811e)) (q (ReplayFast.packedGroup 3 0x2e0698064800b0aac0818bfc8007001c001800500c200a40d78057013209ca002c12b00070024001848700821d640d782ad00160012001c0070556000c5fe800d19ce014c7138022801b00041aa800d002206e401b8a3c801b00040268355067e01ec03e81bb0ada01bc3b0400380020d44155834b000e002401a80a906aa0cfc0268e4d086a3a2c03d807d021202e403381b915ee20c40014007800202a4003400b9196190c7058106800f001c004c0970003002c00080b30012067c00683530672003c050815d013e20345d98e51085a2cda000c00f001a002c041800100120ce41a9819f02ba2ecc2168429166e) (q (ReplayFast.packedGroup 1 0x2400080070006022c00580a900b6039c02880050b9a0034007881b149a082c637400f8b9a172c73e80850472383407e400d80a6067c3d78105174d) (ReplayFast.packedGroup 0 0x5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31537 : (runProg 6 (evenMask 217) (s31537,get4 s31537 0) p31537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h100 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z4898 u12 12) u56 56) u76 76) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31537 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z6713,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7623,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨(R u71 Z331 71),Z6022,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z6846 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2401,Z7834,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R Z623 u5 5),Z6284,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1736 u36 36),Z7088,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2635 u59 59),Z3879⟩,⟨⟨(R u65 Z853 65),Z6476,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7447 u28 28) u80 80),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2955 121),Z5029⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5768,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z6744,Z1129,Z1129⟩,⟨(R Z2185 u110 110),Z7703,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388⟩,⟨⟨(R u71 Z364 71),Z6068,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),(R Z6886 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2461,Z3708⟩,⟨⟨Z653,Z6352,Z653,Z653⟩,⟨Z1758,Z7168,Z1758,Z1758⟩,Z2668,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z6518,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1966,Z7497,Z1966,Z1966⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5850 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z6780 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z7745 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3475⟩,⟨⟨(R u65 Z427 65),(R Z6132 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6918,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u57 Z2516 57),Z3763⟩,⟨⟨(R u7 Z713 7),Z6392,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1854 100),(R Z7238 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z6568 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2007 71),Z7536,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5514⟩⟩,⟨⟨⟨Z290,Z5986,Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z6813,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,(R Z7766 u28 28),Z2336,Z2336⟩,Z3575⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6212,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z6996 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2598,Z3854⟩,⟨⟨Z774,Z6430,Z774,Z774⟩,⟨(R u100 Z1870 100),(R Z7322 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u53 Z2838 53),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1060,Z6648,Z1060,Z1060⟩,⟨(R u100 Z2057 100),(R Z7588 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3302 126),Z5598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5729 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,Z6718,Z1113,Z1113⟩,⟨Z2140,Z7630,Z2140,Z2140⟩,Z3355⟩,⟨⟨(R u7 Z335 7),Z6030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1485,Z6860,Z1485,Z1485⟩,⟨(R u63 Z2411 63),Z7844,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3661⟩,⟨⟨Z631,(R Z6300 u80 80),Z631,Z631⟩,⟨Z1743,Z7096,Z1743,Z1743⟩,Z2646,Z3883⟩,⟨⟨Z864,Z6490,Z864,Z864⟩,⟨Z1928,(R Z7464 u80 80),Z1928,Z1928⟩,(R u121 Z2959 121),Z5036⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5777,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z6751,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2194 43),Z7719,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3415⟩,⟨⟨(R Z386 u80 80),Z6092,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u63 Z1557 63),Z6890,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2475 u64 64),Z3716⟩,⟨⟨Z663,Z6360,Z663,Z663⟩,⟨(R u100 Z1792 100),Z7179,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2694,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z917,Z6530,Z917,Z917⟩,⟨(R Z1976 u110 110),Z7515,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3102,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5954,Z141,Z141⟩,⟨(R u71 Z1175 71),Z6793,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2285 100),(R Z7751 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3519⟩,⟨⟨Z436,Z6152,Z436,Z436⟩,⟨Z1633,(R Z6933 u80 80),Z1633,Z1633⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R u7 Z720 7),Z6404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1858 100),(R Z7250 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2772,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u20 Z980 20),Z6584,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2016 71),Z7558,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3200 126),Z5519⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5994,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6826,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z7779,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3593⟩,⟨⟨(R u43 Z506 43),Z6232,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u65 Z1689 65),Z7037,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2607,Z3861⟩,⟨⟨(R Z783 u12 12),Z6442,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u53 Z1877 53),(R Z7400 u80 80),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R (R Z2874 u117 117) u120 120),Z4929⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6664,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u100 Z2069 100),(R Z7592 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3317,(R (R Z5614 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5744 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z6731,Z1119,Z1119⟩,⟨Z2151,(R Z7688 u28 28),Z2151,Z2151⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R Z6044 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1496,Z6874,Z1496,Z1496⟩,⟨(R (R Z2448 u107 107) u127 127),Z7852,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3670⟩,⟨⟨Z641,(R (R Z6312 u28 28) u80 80),Z641,Z641⟩,⟨(R u100 Z1750 100),Z7124,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2658,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),Z6502,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,(R Z7481 u80 80),Z1937,Z1937⟩,(R u121 Z2963 121),Z5222⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5820 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z6760,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2204 43),(R Z7733 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3443⟩,⟨⟨(R u1 Z396 1),Z6108,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u63 Z1568 63),Z6894,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R Z2501 u110 110),Z3735⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6370,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u100 Z1846 100),(R (R Z7192 u28 28) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R u27 Z935 27),(R Z6544 u28 28),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u7 Z1986 7),(R Z7522 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3118,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,Z5968,Z267,Z267⟩,⟨(R u20 Z1187 20),Z6801,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2310,(R Z7756 u28 28),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u26 Z459 26),Z6180,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1650,Z6960,Z1650,Z1650⟩,Z2560,Z3803⟩,⟨⟨(R u71 Z742 71),(R Z6412 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1862 100),Z7258,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u62 Z2789 62),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u20 Z989 20),Z6604,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2022 71),Z7564,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3206 126),Z5545⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6002,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1358 27),Z6835,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 Z2358 62),Z7812,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3616⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z6248,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1701 65),Z7055,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2612,Z3866⟩,⟨⟨(R u1 Z817 1),Z6450,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u5 5),(R (R Z7413 u28 28) u80 80),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u57 Z2945 57),Z4971⟩,⟨⟨Z1079,Z6682,Z1079,Z1079⟩,⟨Z2083,(R Z7596 u28 28),Z2083,Z2083⟩,Z3321,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z6735,Z1125,Z1125⟩,⟨Z2166,(R Z7693 u28 28),Z2166,Z2166⟩,Z3382⟩,⟨⟨(R u7 Z343 7),Z6056,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1535 126),Z6879,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2452 u107 107) u127 127),Z3691⟩,⟨⟨(R Z649 u69 69),(R Z6332 u80 80),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u100 Z1754 100),(R Z7134 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2663,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z897,Z6510,Z897,Z897⟩,⟨Z1951,Z7490,Z1951,Z1951⟩,(R u126 (R u121 Z2997 121) 126),Z5258⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5835 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z6770,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2243 43),(R Z7738 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3469⟩,⟨⟨(R u65 Z418 65),Z6120,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6898,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R (R Z2506 u80 80) u110 110),Z3756⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6380,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u100 Z1850 100),Z7211,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u53 Z2731 53),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6554 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z7528 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3123,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5976,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1222,Z6807,Z1222,Z1222⟩,⟨(R Z2319 u61 61),(R Z7761 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3568⟩,⟨⟨Z484,Z6192,Z484,Z484⟩,⟨(R Z1657 u80 80),Z6989,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2581 u58 58),Z3833⟩,⟨⟨(R u71 Z749 71),Z6422,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1866 100),Z7285,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2818 126),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u53 Z1038 53),Z6632,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u36 36),Z7581,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6012,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6841 u28 28),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2365 62),Z7822,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3633⟩,⟨⟨Z609,Z6264,Z609,Z609⟩,⟨Z1712,(R (R Z7072 u28 28) u80 80),Z1712,Z1712⟩,Z2620,Z3875⟩,⟨⟨(R u65 Z845 65),Z6462,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u69 69),(R (R Z7434 u28 28) u80 80),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2951 121),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R Z1101 u30 30),Z6704,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7615,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3327,(R (R Z5644 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,Z6715,Z1109,Z1109⟩,⟨(R u121 Z2128 121),Z7624,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R u71 Z332 71),Z6024,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z6847 u28 28),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u43 Z2402 43),Z7837,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3645⟩,⟨⟨(R Z625 u5 5),Z6288,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1738 u36 36),Z7091,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2640,Z3880⟩,⟨⟨(R u65 Z854 65),Z6482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z7450 u28 28) u80 80),Z1924,Z1924⟩,(R u121 Z2956 121),Z5030⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5771 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z6746,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z7709,Z2186,Z2186⟩,Z3390⟩,⟨⟨(R u71 Z366 71),Z6076,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z6887,Z1553,Z1553⟩,Z2463,Z3710⟩,⟨⟨Z654,Z6354,Z654,Z654⟩,⟨Z1763,Z7175,Z1763,Z1763⟩,(R u20 Z2670 20),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6524,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),Z7498,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5266⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5854 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z6782 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2279 100),(R Z7747 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3509⟩,⟨⟨(R u65 Z428 65),Z6136,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z6919,Z1606,Z1606⟩,(R u57 (R u53 Z2518 53) 57),Z3775⟩,⟨⟨(R u7 Z714 7),Z6394,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1855 100),Z7241,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u20 Z974 20),Z6572,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2010 71),Z7543,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3195 126),Z5515⟩⟩,⟨⟨⟨Z291,Z5988,Z291,Z291⟩,⟨(R (R Z1234 u84 84) u120 120),Z6814,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2342 u110 110),(R Z7767 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3579⟩,⟨⟨(R Z491 u90 90),Z6216,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1668 1),(R Z6998 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2599,Z3858⟩,⟨⟨(R Z779 u12 12),Z6432,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R Z7357 u28 28),Z1871,Z1871⟩,(R u63 (R u53 Z2839 53) 63),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1070 u69 69),Z6650,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2058,(R Z7589 u28 28),Z2058,Z2058⟩,(R u126 Z3303 126),Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5735 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z6720,Z1114,Z1114⟩,⟨Z2143,Z7631,Z2143,Z2143⟩,Z3359⟩,⟨⟨(R u7 Z336 7),Z6032,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1487,Z6865,Z1487,Z1487⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7846,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3663⟩,⟨⟨Z632,(R Z6304 u80 80),Z632,Z632⟩,⟨Z1744,(R Z7097 u28 28),Z1744,Z1744⟩,Z2649,Z3885⟩,⟨⟨(R u26 Z869 26),Z6492,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1931,(R Z7465 u80 80),Z1931,Z1931⟩,(R u121 Z2960 121),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5780 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z6753,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2196 43),Z7723,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3417⟩,⟨⟨Z387,Z6094,Z387,Z387⟩,⟨(R u27 Z1558 27),(R Z6891 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2477 u64 64),Z3726⟩,⟨⟨Z667,(R Z6362 u28 28),Z667,Z667⟩,⟨(R u100 Z1797 100),Z7184,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u100 Z2695 100),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6532,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1977,Z7518,Z1977,Z1977⟩,Z3106,Z5287⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z5956,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1177,Z6795,Z1177,Z1177⟩,⟨Z2295,(R Z7752 u28 28),Z2295,Z2295⟩,Z3521⟩,⟨⟨Z440,Z6168,Z440,Z440⟩,⟨Z1637,(R (R Z6936 u28 28) u80 80),Z1637,Z1637⟩,(R u121 Z2541 121),Z3783⟩,⟨⟨(R u7 Z722 7),Z6406,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),(R Z7252 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u20 Z982 20),Z6592,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2018 71),Z7559,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3201 126),Z5534⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5996,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6829 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),Z7791,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3613⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z6236 u80 80),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u65 Z1692 65),(R Z7038 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2608,Z3862⟩,⟨⟨(R Z784 u12 12),Z6444,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u53 Z1879 53),(R Z7408 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4931⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6668,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2071,(R Z7593 u28 28),Z2071,Z2071⟩,Z3318,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z6732,Z1121,Z1121⟩,⟨(R Z2157 u58 58),(R Z7690 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3376⟩,⟨⟨(R u7 Z340 7),Z6048,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1497,Z6875,Z1497,Z1497⟩,(R Z2449 u107 107),Z3677⟩,⟨⟨Z644,(R Z6316 u80 80),Z644,Z644⟩,⟨(R u100 Z1751 100),Z7126,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2660,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6504,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1940,(R Z7482 u80 80),Z1940,Z1940⟩,(R u121 Z2964 121),Z5227⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z6762,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),(R Z7734 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3445⟩,⟨⟨(R u1 Z398 1),(R Z6112 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,Z6895,Z1581,Z1581⟩,(R (R Z2502 u80 80) u110 110),Z3737⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6372,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u100 Z1847 100),Z7202,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u53 Z2722 53),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨Z956,(R Z6548 u28 28),Z956,Z956⟩,⟨(R u7 Z1987 7),(R Z7524 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3119,Z5296⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5970 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u20 Z1193 20),Z6802,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2313,(R Z7758 u28 28),Z2313,Z2313⟩,Z3563⟩,⟨⟨(R u26 Z460 26),Z6184,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1653 u80 80),(R Z6961 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2563,Z3806⟩,⟨⟨(R u71 Z745 71),Z6416,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1863 100),Z7261,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u62 Z2790 62),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6620,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2023 71),(R Z7568 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3208 126),(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6004,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z6836,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u62 Z2360 62),Z7813,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3619⟩,⟨⟨Z599,Z6252,Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z7058 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,Z3868⟩,⟨⟨(R u1 Z823 1),Z6452,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z7418 u80 80),Z1899,Z1899⟩,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z4983⟩,⟨⟨Z1082,Z6684,Z1082,Z1082⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7602,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3323,Z5633⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5763,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,Z6737,Z1126,Z1126⟩,⟨Z2171,(R Z7694 u28 28),Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u7 Z344 7),Z6058,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1536 126),Z6881,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2453 u107 107) u127 127),Z3692⟩,⟨⟨(R Z650 u69 69),(R Z6340 u80 80),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1755,(R Z7136 u28 28),Z1755,Z1755⟩,Z2664,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z909,Z6512,Z909,Z909⟩,⟨Z1954,(R Z7491 u28 28),Z1954,Z1954⟩,(R u121 Z3046 121),Z5260⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5840 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z6772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2245 43),(R Z7740 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3470⟩,⟨⟨(R u65 Z421 65),Z6124,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6899,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2507,Z3759⟩,⟨⟨Z705,Z6384,Z705,Z705⟩,⟨(R u100 Z1851 100),Z7212,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u53 Z2732 53),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z6560 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R Z7529 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,Z5978,Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z6808 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2320 u61 61),(R Z7763 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3569⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6196 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1658 u80 80),Z6990,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2582 u58 58),Z3835⟩,⟨⟨(R u71 Z751 71),Z6424,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1867 100),(R Z7293 u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z2821 u117 117) u120 120),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1044 u5 5),Z6636,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R Z2053 u36 36) u56 56),Z7584,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5566⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6014,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,(R Z6843 u28 28),Z1447,Z1447⟩,⟨(R u62 Z2367 62),Z7825,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3635⟩,⟨⟨Z615,Z6268,Z615,Z615⟩,⟨Z1729,(R Z7077 u80 80),Z1729,Z1729⟩,Z2623,Z3876⟩,⟨⟨(R u65 Z847 65),Z6466,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7442 u80 80),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2952 121),Z5013⟩,⟨⟨Z1103,Z6708,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z7616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328,Z5709⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,(R Z6716 u80 80),Z1110,Z1110⟩,⟨(R Z2131 u107 107),Z7625,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3352⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6026,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1475,Z6853,Z1475,Z1475⟩,⟨(R u63 Z2404 63),Z7840,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3649⟩,⟨⟨Z628,Z6292,Z628,Z628⟩,⟨(R u100 Z1740 100),Z7092,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2644,Z3881⟩,⟨⟨(R u65 Z856 65),Z6484,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R (R Z7451 u28 28) u80 80),Z1925,Z1925⟩,(R u121 Z2957 121),Z5031⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5772,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z6748,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u110 110),Z7715,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3412⟩,⟨⟨(R u71 Z367 71),Z6080,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u27 Z1554 27),Z6888,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2469,Z3713⟩,⟨⟨Z656,Z6356,Z656,Z656⟩,⟨Z1765,Z7177,Z1765,Z1765⟩,(R u20 Z2675 20),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z6526,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u110 110),Z7499,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5269⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5860 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R (R Z6783 u28 28) u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z7749 u28 28),Z2280,Z2280⟩,Z3512⟩,⟨⟨(R u65 Z430 65),Z6144,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R Z6922 u28 28),Z1614,Z1614⟩,(R u57 Z2522 57),Z3776⟩,⟨⟨(R u7 Z716 7),Z6398,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1856 100),Z7245,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R u53 Z2744 53) u61 61),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z976 20),Z6576,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2012 71),Z7548,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3197 126),Z5516⟩⟩,⟨⟨⟨Z292,(R Z5990 u28 28),Z292,Z292⟩,⟨(R u121 Z1279 121),Z6815,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u110 110),(R Z7768 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3589⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6224,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),Z7019,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2602,Z3859⟩,⟨⟨(R Z780 u12 12),Z6434,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u53 Z1874 53),Z7396,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4924⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6652,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u100 Z2061 100),(R Z7590 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3306 126),Z5603⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5736,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1115,Z6728,Z1115,Z1115⟩,⟨Z2145,Z7679,Z2145,Z2145⟩,Z3372⟩,⟨⟨(R u7 Z337 7),Z6036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1490,Z6867,Z1490,Z1490⟩,⟨Z2429,Z7847,Z2429,Z2429⟩,Z3665⟩,⟨⟨Z635,(R Z6306 u80 80),Z635,Z635⟩,⟨Z1746,Z7098,Z1746,Z1746⟩,Z2651,Z3886⟩,⟨⟨(R u26 Z873 26),(R Z6494 u28 28),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1935,(R Z7475 u80 80),Z1935,Z1935⟩,(R u121 Z2961 121),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5786 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z6754 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2198 43),Z7724,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3420⟩,⟨⟨(R u1 Z389 1),Z6100,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6892,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,Z2485,Z3727⟩,⟨⟨Z683,(R Z6364 u28 28),Z683,Z683⟩,⟨(R (R Z1817 u67 67) u107 107),Z7186,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u100 Z2700 100),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),(R Z6538 u28 28),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u7 Z1981 7),Z7519,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3114,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5960,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1182,(R Z6796 u28 28),Z1182,Z1182⟩,⟨Z2297,(R Z7753 u28 28),Z2297,Z2297⟩,Z3524⟩,⟨⟨(R u26 Z446 26),Z6172,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1639,Z6946,Z1639,Z1639⟩,(R u121 Z2542 121),Z3789⟩,⟨⟨(R u7 Z723 7),Z6408,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1860 100),(R Z7254 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R u20 Z983 20),Z6596,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2019 71),Z7561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3203 126),Z5537⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5998,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z6830,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 Z2354 62),Z7800,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3614⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6240,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z7039,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2610,Z3863⟩,⟨⟨Z811,Z6446,Z811,Z811⟩,⟨(R u53 Z1885 53),(R Z7409 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z1076,Z6672,Z1076,Z1076⟩,⟨(R u100 Z2074 100),(R Z7594 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3319,Z5627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5750 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R Z6733 u80 80),Z1123,Z1123⟩,⟨(R Z2159 u58 58),(R Z7691 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3378⟩,⟨⟨(R u7 Z341 7),Z6050,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1498,Z6876,Z1498,Z1498⟩,(R (R Z2450 u107 107) u127 127),Z3689⟩,⟨⟨(R Z646 u69 69),(R Z6324 u80 80),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1752 100),(R Z7128 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2661,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u26 Z881 26),Z6506,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1945,(R Z7484 u80 80),Z1945,Z1945⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5825 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R Z6764 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z7736 u28 28),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,Z3446⟩,⟨⟨(R u1 Z405 1),Z6116,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1582,Z6896,Z1582,Z1582⟩,(R (R Z2503 u80 80) u110 110),Z3739⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6374,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u100 Z1848 100),Z7204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u53 Z2723 53),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z6550 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1990 7),(R Z7526 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3120,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z5972 u80 80),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1206 u56 56),Z6803,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2316 u61 61),(R Z7759 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3564⟩,⟨⟨(R Z462 u12 12),Z6188,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1655 u80 80),Z6968,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2572,Z3823⟩,⟨⟨(R u71 Z746 71),Z6418,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1864 100),Z7262,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 Z2815 126),(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1023,Z6622,Z1023,Z1023⟩,⟨Z2024,(R Z7578 u28 28),Z2024,Z2024⟩,(R u126 (R Z3210 u110 110) 126),Z5559⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6008,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6837,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),Z7818,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3620⟩,⟨⟨Z605,(R Z6256 u28 28),Z605,Z605⟩,⟨(R u65 Z1704 65),(R Z7068 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2614,Z3873⟩,⟨⟨(R u65 Z840 65),(R Z6456 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R Z7421 u80 80),Z1902,Z1902⟩,(R u121 Z2949 121),Z5004⟩,⟨⟨Z1088,Z6688,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7603,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3324,(R (R Z5635 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5765 u56 56) u120 120),Z35,Z35⟩,⟨Z1127,Z6739,Z1127,Z1127⟩,⟨Z2177,(R Z7695 u28 28),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u71 Z361 71),Z6060,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),Z6884,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2454,Z3696⟩,⟨⟨(R Z651 u69 69),(R Z6348 u80 80),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1756,Z7158,Z1756,Z1756⟩,Z2665,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6514,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z7494,Z1957,Z1957⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z5261⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z6775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2248 43),(R Z7742 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3471⟩,⟨⟨(R u65 Z422 65),Z6128,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1603 u127 127),Z6900,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z2509 57),Z3760⟩,⟨⟨(R u7 Z707 7),Z6386,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1852 100),Z7216,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u53 Z2735 53),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6562 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1996 7),(R Z7530 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3157 121) 126),Z5511⟩⟩,⟨⟨⟨Z288,Z5980,Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),Z6809,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,(R Z7764 u28 28),Z2332,Z2332⟩,Z3570⟩,⟨⟨(R Z488 u76 76),Z6200,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,(R Z6993 u28 28),Z1659,Z1659⟩,(R Z2584 u58 58),Z3837⟩,⟨⟨(R Z754 u80 80),Z6426,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1868 100),(R Z7294 u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2825,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z1051,Z6644,Z1051,Z1051⟩,⟨(R (R Z2055 u36 36) u56 56),Z7585,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z6844 u28 28),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z7830,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3641⟩,⟨⟨(R Z620 u5 5),Z6272,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1734 u36 36),(R Z7079 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2632,Z3877⟩,⟨⟨(R u65 Z849 65),Z6468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z7445 u28 28) u80 80),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2953 121),Z5014⟩,⟨⟨Z1105,Z6710,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z7619,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333,Z5710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z6717,Z1112,Z1112⟩,⟨Z2136,Z7627,Z2136,Z2136⟩,Z3353⟩,⟨⟨Z334,Z6028,Z334,Z334⟩,⟨Z1484,Z6854,Z1484,Z1484⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7843,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3651⟩,⟨⟨Z629,(R Z6296 u80 80),Z629,Z629⟩,⟨(R u100 Z1741 100),Z7093,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2645,Z3882⟩,⟨⟨Z859,Z6488,Z859,Z859⟩,⟨Z1926,(R Z7463 u80 80),Z1926,Z1926⟩,(R u121 Z2958 121),(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5776 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z6750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2188 u110 110),Z7716,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),Z6084,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1555,Z6889,Z1555,Z1555⟩,Z2472,Z3715⟩,⟨⟨Z657,Z6358,Z657,Z657⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7178 u28 28),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u20 Z2681 20),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6528,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),(R Z7512 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5271⟩⟩,⟨⟨⟨Z87,(R (R Z5866 u56 56) u120 120),Z87,Z87⟩,⟨(R u71 Z1174 71),(R Z6791 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2282 100),(R Z7750 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3517⟩,⟨⟨(R u65 Z431 65),Z6148,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6932 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 (R u53 Z2524 53) 57),Z3780⟩,⟨⟨(R u7 Z719 7),Z6400,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1857 100),(R Z7248 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R u53 Z2745 53) u61 61),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),Z6580,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2013 71),Z7549,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3199 126),(R (R Z5518 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5992 u28 28),Z293,Z293⟩,⟨(R u121 Z1280 121),Z6816,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u110 110),Z7778,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3591⟩,⟨⟨Z493,Z6228,Z493,Z493⟩,⟨(R u1 Z1674 1),Z7031,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2605,Z3860⟩,⟨⟨Z782,Z6440,Z782,Z782⟩,⟨Z1876,(R Z7398 u80 80),Z1876,Z1876⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4926⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6656,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2067 100),(R Z7591 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z3315 u120 120) u127 127),Z5609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5740 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,Z6729,Z1118,Z1118⟩,⟨Z2147,Z7685,Z2147,Z2147⟩,Z3373⟩,⟨⟨(R u7 Z338 7),Z6040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1495,Z6870,Z1495,Z1495⟩,⟨Z2431,Z7849,Z2431,Z2431⟩,Z3666⟩,⟨⟨Z637,(R Z6308 u80 80),Z637,Z637⟩,⟨(R u100 Z1749 100),Z7105,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2656,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6500,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1936,(R Z7476 u80 80),Z1936,Z1936⟩,(R u121 Z2962 121),(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z6755,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2200 43),Z7727,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),Z6104,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6893,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2488,Z3733⟩,⟨⟨Z695,Z6368,Z695,Z695⟩,⟨(R u100 Z1845 100),(R Z7189 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u100 Z2706 100),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z6542 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u7 Z1984 7),Z7520,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3117,Z5292⟩⟩,⟨⟨⟨Z247,Z5964,Z247,Z247⟩,⟨Z1184,Z6799,Z1184,Z1184⟩,⟨Z2304,(R Z7754 u28 28),Z2304,Z2304⟩,Z3531⟩,⟨⟨(R u26 Z450 26),(R Z6176 u80 80),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1643,Z6957,Z1643,Z1643⟩,(R Z2556 u117 117),Z3801⟩,⟨⟨(R u7 Z725 7),(R Z6410 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1861 100),(R Z7256 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u20 Z986 20),Z6600,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2021 71),Z7562,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126),(R (R Z5539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6000,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6832,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2356 62),Z7809,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3615⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z6244,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1700 65),Z7054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2611,Z3864⟩,⟨⟨(R u1 Z814 1),Z6448,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1888 53),(R Z7412 u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R Z2877 u117 117) u127 127),Z4968⟩,⟨⟨Z1077,Z6680,Z1077,Z1077⟩,⟨(R Z2080 u120 120),(R Z7595 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3320,(R (R Z5629 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,Z6734,Z1124,Z1124⟩,⟨Z2164,(R Z7692 u28 28),Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u7 Z342 7),Z6052,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1530 126),Z6878,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2451 u127 127),Z3690⟩,⟨⟨(R Z647 u69 69),(R Z6328 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1753 100),(R Z7132 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2662,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u26 Z882 26),Z6508,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1949,(R Z7486 u80 80),Z1949,Z1949⟩,(R u126 (R u121 Z2996 121) 126),Z5241⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5829 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z6769 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z7737 u28 28),Z2242,Z2242⟩,Z3449⟩,⟨⟨(R u65 Z415 65),Z6118,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1600 u91 91),Z6897,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2504 u80 80) u110 110),Z3742⟩,⟨⟨(R Z703 u110 110),Z6376,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1849 100),(R Z7205 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u53 Z2729 53),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6552 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),(R Z7527 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3121,Z5301⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5974,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1210,Z6804,Z1210,Z1210⟩,⟨(R Z2318 u61 61),(R Z7760 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3566⟩,⟨⟨Z473,Z6190,Z473,Z473⟩,⟨(R Z1656 u80 80),Z6969,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2576,Z3830⟩,⟨⟨(R u71 Z748 71),Z6420,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1865 100),Z7269,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u126 Z2816 126),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u53 Z1032 53),Z6628,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,Z7579,Z2030,Z2030⟩,(R u63 Z3231 63),Z5561⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6010,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6839 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),Z7820,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3632⟩,⟨⟨Z606,Z6260,Z606,Z606⟩,⟨Z1706,(R Z7069 u80 80),Z1706,Z1706⟩,Z2619,Z3874⟩,⟨⟨(R u65 Z843 65),Z6460,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,(R Z7431 u80 80),Z1908,Z1908⟩,(R u121 Z2950 121),Z5005⟩,⟨⟨(R Z1098 u30 30),Z6694,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2091 57),Z7609,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3326,(R (R Z5640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5766,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z6741,Z1128,Z1128⟩,⟨(R Z2183 u110 110),(R Z7696 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386⟩,⟨⟨(R u71 Z363 71),(R Z6064 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),Z6885,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2459,Z3707⟩,⟨⟨Z652,Z6350,Z652,Z652⟩,⟨Z1757,Z7164,Z1757,Z1757⟩,Z2666,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6516,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1963,Z7496,Z1963,Z1963⟩,Z3071,Z5262⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5844 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z6779 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z7743 u28 28),Z2254,Z2254⟩,Z3472⟩,⟨⟨(R u65 Z424 65),(R Z6130 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6914,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u57 (R u53 Z2512 53) 57),Z3762⟩,⟨⟨(R u7 Z710 7),Z6390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1853 100),(R Z7217 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u53 Z2738 53),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),(R Z6566 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1997 7),Z7535,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3191 62),Z5513⟩⟩,⟨⟨⟨Z289,Z5984,Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),Z6811,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2334,(R Z7765 u28 28),Z2334,Z2334⟩,Z3572⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6208,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6995 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2585 u58 58),Z3840⟩,⟨⟨Z768,Z6428,Z768,Z768⟩,⟨(R u100 Z1869 100),(R (R Z7297 u28 28) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u63 (R u53 Z2836 53) 63),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩,⟨⟨Z1054,Z6646,Z1054,Z1054⟩,⟨(R (R Z2056 u36 36) u56 56),Z7586,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6020,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6845 u28 28),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2370,Z7831,Z2370,Z2370⟩,Z3642⟩,⟨⟨(R Z621 u5 5),Z6276,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1735 u36 36),Z7086,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2634 u59 59),Z3878⟩,⟨⟨(R u65 Z851 65),Z6472,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7446 u28 28) u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2954 121),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z1106,Z6712,Z1106,Z1106⟩,⟨(R u121 Z2119 121),Z7620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339,(R (R Z5714 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31537 ok31537)
