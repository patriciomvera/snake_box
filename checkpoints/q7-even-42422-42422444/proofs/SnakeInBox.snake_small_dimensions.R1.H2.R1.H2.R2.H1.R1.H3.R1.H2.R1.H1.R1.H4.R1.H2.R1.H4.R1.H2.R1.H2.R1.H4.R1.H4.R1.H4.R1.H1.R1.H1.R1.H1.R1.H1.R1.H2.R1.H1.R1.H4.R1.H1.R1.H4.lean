import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26309 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 981890277923356712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 125351037157460) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 1044931879969292300) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143965709) (lf 900822189384204346) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 134701986775060) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 6272613643467817746454) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 136348770959446) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 7114227764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 8560036937906308562980) (lf 3457321) (lf 3457321))) (node (node (lf 121506572230797) (lf 900805693018800156) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 1026926274868314176) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 7305766411889671651336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375461) (lf 8560226107782356140102) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 7113867275) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1026932871938015272) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1026940568519524438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522337872) (lf 5903651739295679725588) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 385041) (lf 105558753935371) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1008900880974118956) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 96767761670176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105569) (lf 891809493309505558) (lf 2105569) (lf 2105569))) (node (node (lf 10671546515) (lf 1117018059967332363) (lf 10671546515) (lf 10671546515)) (node (lf 12685107357) (lf 864793388674187322) (lf 12685107357) (lf 12685107357)) (node (lf 12913148743045081579550) (lf 7305577260705321746440) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359035) (lf 101166882275366) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 85769021194268) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 8043699260418551283784) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 13221601413) (lf 13221601413)) (node (lf 1333088032240467976) (lf 1008926169741606952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082885) (lf 9150612004428334268512) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 8560009907512451268628) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1117002668079775816) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 1026915280154820652) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038389123694614) (lf 909820591069544490) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 1008892084880736284) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 102260353433658) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 792718205939564552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195205) (lf 855780697632653354) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 837764092583575592) (lf 2214830097) (lf 2214830097)) (node (lf 113812943986883) (lf 1117002666804428872) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 828744804203675660) (lf 66527500754985) (lf 66527500754985)) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 9060401204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 94563637559340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 666609718919331852) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 891813891221798932) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 123154362794068) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 918844280247222324) (lf 12416606375) (lf 12416606375)) (node (lf 991317) (lf 134703329247300) (lf 991317) (lf 991317)) (node (lf 3375389) (lf 7674584212968361459744) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 918820090991247388) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 9150593969139103825978) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 1044946176036372554) (lf 3342673) (lf 3342673))) (node (node (lf 1008911880453079184) (lf 5771788328) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899528713) (lf 1026932871938080844) (lf 4899528713) (lf 4899528713)) (node (lf 59930564976683) (lf 792721504742932492) (lf 59930564976683) (lf 59930564976683)) (lf 85770967351324)))) (node (node (node (node (lf 1204357) (lf 112155286634507) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1116998268757737512) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595131529) (lf 1026940568519524436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 8781559983183671934988) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 102263910203450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 900814489246040108) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 1103469879702585366) (lf 5436448841) (lf 5436448841)) (node (lf 1941725) (lf 7305631311597431685142) (lf 1941725) (lf 1941725))) (node (node (lf 5704491029) (lf 1117012562409111563) (lf 5704491029) (lf 5704491029)) (node (lf 105016045559979) (lf 125351037157428) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 7453115184498247565320) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 882802294994272292) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 8412616103305648078876) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150531) (lf 1008911876090413120) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 94567060111404) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 119852807913512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 123152416637014) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958515) (lf 7231817312605183361044) (lf 958515) (lf 958515))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1116987273641623596) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 134701986906148) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 909828289865531414) (lf 17248821441) (lf 17248821441))) (node (node (lf 188437) (lf 1117019160754192486) (lf 188437) (lf 188437)) (node (lf 864795044787617948) (lf 900822185693216826) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967070927) (lf 5903633718300100444168) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 1044931881714122790) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1026906483659030556) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 9150503904843137646664) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071984270166999238) (lf 828743704692031500) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 94565113888779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58826892337187) (lf 1117012562409111592) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323589) (lf 1117018059967381604) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 6272640663966070390804) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 981896874993221643) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 102260219002932) (lf 1466419) (lf 1466419)) (node (lf 712789) (lf 134702926528574) (lf 712789) (lf 712789)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1116978477548240924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564847) (lf 102261695610938) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 7305631303900850290696) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227975) (lf 1044931881982558250) (lf 3227975) (lf 3227975))) (node (node (lf 6510092321) (lf 94563637493800) (lf 6510092321) (lf 6510092321)) (node (lf 1035937878814244998) (lf 8412724213885960978504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 6051225687487578062860) (lf 66527500738601) (lf 66527500738601)) (lf 3383707))) (node (node (node (lf 109960357789828) (lf 123154362794036) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403915789) (lf 1026915279751774252) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 96766419443724) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461544) (lf 1044936278552674324) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14027202705) (lf 125353654517844) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 1008916274136809524) (lf 12416508055) (lf 12416508055)) (node (lf 991305) (lf 134705745166440) (lf 991305) (lf 991305)) (node (lf 3522845) (lf 101166882226208) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 1008892084880834588) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 900825484228100160) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 55531981545509) (lf 855780695350951944) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178841) (lf 1044943977549987910) (lf 3178841) (lf 3178841))) (node (node (lf 2885984291) (lf 126450682724392) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1026932871938097228) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 792723703766220812) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 85771235803164)))) (node (node (node (node (lf 1335431) (lf 9060401192) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 981894675969933352) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560226109437932765320) (lf 1035951066443415636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503516619794991923246) (lf 6272568606372032331796) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 1008908580441292858) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 900814490588217388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1103509462121775126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248805055) (lf 792723704437309462) (lf 17248805055) (lf 17248805055))) (node (node (lf 85771907383428) (lf 1035951066443415563) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1026940568519524404) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 5903624711100845686792) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 1044931881579905060) (lf 3506477) (lf 3506477))) (node (node (lf 8117414157133615939732) (lf 918820091662532636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 1116998268757917760) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 8560181037701221892104) (lf 61029808136231) (lf 61029808136231)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 900814492534374444) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 7114227752) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 1117018059967332438) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 6125039689778361270292) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 109956800512007) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1116987273641639980) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103490771363348516) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 2214764553) (lf 85765396955164) (lf 2214764553) (lf 2214764553)) (node (lf 1432179870104141854) (lf 8412616119798322495546) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6510338129) (lf 792716006916276232) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 8265123215508996046876) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 1026930672914825288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071983720075411622) (lf 7453151215494289850380) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251))) (node (node (node (lf 581639) (lf 102258474123275) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1103472077786349576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991349) (lf 7453232284685629177876) (lf 991349) (lf 991349))) (node (node (lf 2214731785) (lf 112157300195339) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 1116994970222805044) (lf 1466515) (lf 1466515)) (node (lf 8120885321) (lf 114361021407312) (lf 8120885321) (lf 8120885321)) (node (lf 3326223) (lf 7305658335394219212826) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 774704903452196892) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1026922976333447226) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 108864000622662) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 1026915279751708712) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 1026930673317609544) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 7231817308207136849932) (lf 136904835916005) (lf 136904835916005)) (lf 774704907143184412))) (node (node (node (lf 221195) (lf 7113965579) (lf 221195) (lf 221195)) (node (lf 1351139264859291660) (lf 8043618180232095678508) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14027448523) (lf 1044912087619141644) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 7674728321559367811092) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 136348770959444) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128022) (lf 112155958018100) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696389844703002698) (lf 1103509465208782916) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162407) (lf 1044931881311469600) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 1116978477548339228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 936845488643768328) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490139) (lf 7674737351848366751806) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 102260353220648) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 9150566957436944203852) (lf 7047094345) (lf 7047094345)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821)) (lf 1026906486007955484)))) (node (node (node (node (lf 1597579) (lf 125353654517800) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 112155823800360) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 7449944145) (lf 7305586274501646270484) (lf 7449944145) (lf 7449944145))) (node (node (lf 7526974222789667537028) (lf 102263910383674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 918828889097732140) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 936833393143447578) (lf 123709085556937) (lf 123709085556937)) (node (lf 17181687998) (lf 7674593214670058078230) (lf 17181687998) (lf 17181687998))) (node (node (lf 10470203524) (lf 1117015860944044043) (lf 10470203524) (lf 10470203524)) (node (lf 846779546229620890) (lf 1117015860944044084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008927827197264028) (lf 792714907404632072) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3424565) (lf 8560181053094384680996) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 981870486714220572) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9150593972437638709312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643239) (lf 8560226073697495678984) (lf 128108608643239) (lf 128108608643239)) (lf 3539307))) (node (node (node (lf 11074084997) (lf 94567328809004) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 125351037157416) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7231844334202947633172) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 981879283881033772) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308434414017740820) (lf 1103490771497566246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 6051252716781923729434) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 918820090991149084) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 918836584336949306) (lf 1581247) (lf 1581247)) (node (lf 123710025212113) (lf 7305586267904576503816) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 7305793449980110340134) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 9150611967044938924060) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1008916274136924232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 8781316788803793485836) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 1630343) (lf 112155286732811) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 837764092583641132) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 1103490769484300296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 891809493175287828) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 105558888153140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120967253) (lf 127555160940648) (lf 8120967253) (lf 8120967253)) (node (lf 3195163) (lf 792727003240677402) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 774704904928591900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 8412697184591615311930) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 828753600028393480) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 891820490170613828) (lf 3490125) (lf 3490125))) (node (node (lf 864779649745649808) (lf 105557411659816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436416071) (lf 1117002666804592712) (lf 5436416071) (lf 5436416071)) (node (lf 136355080093924) (lf 8559982881516640485388) (lf 136355080093924) (lf 136355080093924)) (lf 837755296490422283))) (node (node (node (lf 1269899) (lf 136347495333899) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 7379562415175108132908) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 1103469879568367636) (lf 13893198023) (lf 13893198023)) (node (lf 208915397509228) (lf 6125012669280108625942) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 125353654517846) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 119852807913524) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350219) (lf 1103512766159634536) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 792724804888477732) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 864776895999770652) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 9150503900445091135552) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 891813890416492552) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408225) (lf 7674755369545411149892) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 1116994970222805032) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 9150611993433217990732) (lf 114912455614661) (lf 114912455614661)) (node (lf 893005) (lf 792727002301153292) (lf 893005) (lf 893005)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3489988619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 126450683002964) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 8560145011103226118156) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932933) (lf 918836583665713163) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 96766956363796) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 792721505414021142) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 136347495596084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 792710509358055432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 792727003911766052) (lf 3522857) (lf 3522857))) (node (node (lf 88521223348365) (lf 900805693153017884) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1035933474257272896) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 7305793433487435923464) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391845))) (node (node (node (lf 1089541) (lf 136348502523944) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 112157300195368) (lf 125355869642884) (lf 125355869642884)) (node (lf 113813212455107) (lf 1035947767908483158) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317388120144) (lf 6051225691885624573972) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 385035) (lf 105562445086784) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1026915279752036396) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 134702523744288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105537) (lf 936845489583292438) (lf 2105537) (lf 2105537))) (node (node (lf 86871553228934) (lf 1117018061242564708) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 864793388808405050) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 7453151213295266594824) (lf 15101321435) (lf 15101321435)) (node (lf 3391803) (lf 891809494383247398) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 1116978477548601372) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 1035922479140667403) (lf 11074183301) (lf 11074183301)) (node (lf 1333122667058085924) (lf 1026940568519524392) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082829) (lf 9150621011627589025888) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 792723704303091732) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 112159246417996) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272597) (lf 1103492970789290026) (lf 6510272597) (lf 6510272597)) (node (lf 3260685) (lf 7674566195271317061658) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 1026906483658653724) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564859) (lf 981886979388637242) (lf 1564859) (lf 1564859)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 891809494651682858) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 864785690750451752) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520195) (lf 8412697192288196706376) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 7231799293808627335180) (lf 8121032805) (lf 8121032805)) (lf 3473789))) (node (node (node (lf 79174032212100) (lf 5771788299) (lf 79174032212100) (lf 79174032212100)) (node (lf 837765199679471754) (lf 94563771777068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 693631316683603980) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 909828289731313684) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 123154631229524) (lf 14026940553) (lf 14026940553)) (node (lf 12416606359) (lf 109956800512052) (lf 12416606359) (lf 12416606359)) (node (lf 8120967241) (lf 134703463465030) (lf 8120967241) (lf 8120967241)) (node (lf 3440925) (lf 792724804620042272) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 85767544537116) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 792727002032717832) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 1044949474571255888) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453062800) (lf 119852807651368) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259986953) (lf 112157300260940) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 7231844329804901122060) (lf 61030076604459) (lf 61030076604459)) (lf 85767544340491)))) (node (node (node (node (lf 1335429) (lf 9060384808) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 918844280247222312) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035209) (lf 119853881704532) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960551) (lf 5903633724897170210836) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 102260353220619) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 8043681230626878980140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 1103472078725873686) (lf 6510223437) (lf 6510223437)) (node (lf 1941693) (lf 7674566193072293806102) (lf 1941693) (lf 1941693))) (node (node (lf 5704687637) (lf 1117012563684425818) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276715) (lf 126450683002932) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 7674476113383164837896) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 891809494249029668) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 8486403079600620503068) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 1026926274868330560) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 8560172030501967134728) (lf 61029942616135) (lf 61029942616135)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 94561490010123) (lf 4630585349) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 123151745450024) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981897982156300426) (lf 1117015860944044118) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007735) (lf 7305604288900155785236) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 105560230330379) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 981879282807259180) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 96768030105636) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 2214780937) (lf 136347495776267) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 900822185827434554) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 6051207670890045292552) (lf 14967070879) (lf 14967070879)) (node (lf 3162431) (lf 882806693175001126) (lf 3162431) (lf 3162431))) (node (node (lf 10805829787) (lf 1035913683047989276) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649893058) (lf 109956934828104) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1071984270166999206) (lf 7010429357724455305228) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3252619))) (node (node (node (lf 73735) (lf 1116987273641295879) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1026943867054456872) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1103463281693196296) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 792724803814735892) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1026932871938015243) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 102260353220660) (lf 3959857203) (lf 3959857203)) (node (lf 6510272585) (lf 134703329181764) (lf 6510272585) (lf 6510272585)) (node (lf 3244303) (lf 792724804217389082) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 774704901304713244) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564831) (lf 1116994970223018042) (lf 1564831) (lf 1564831)) (node (lf 9445746397716005126304) (lf 7674566185375712411656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260743) (lf 909828291207708714) (lf 3260743) (lf 3260743))) (node (node (lf 106113677910173) (lf 94563771711528) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177416278150) (lf 1008916274808094792) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777)) (lf 85764591550475))) (node (node (node (lf 109960827576454) (lf 123154631229492) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351104630041640972) (lf 1035922479140732972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 134701986709516) (lf 6375989319) (lf 6375989319)) (node (lf 140754200461496) (lf 1071957876316946452) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7674638256168252833928) (lf 126450682986507) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12013854871) (lf 1026930672914726964) (lf 12013854871) (lf 12013854871)) (node (lf 12691900407449786155080) (lf 909831586185822270) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3178789) (lf 882802294725836832) (lf 3178789) (lf 3178789))) (node (node (lf 10477894764999764770828) (lf 1026906483658752028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 900825484362317888) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 882802293115224072) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 1044949475108126800) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 136347495333928) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 1035940071327055948) (lf 7047028805) (lf 7047028805)) (node (lf 109412288167125515646877738) (lf 7453223273088327909388) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 981870486713761803)))) (node (node (node (node (lf 1597575) (lf 9328836648) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1026930672914726952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044945627757707400) (lf 123152416637012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 792716007721582612) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 1026922976333217803) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 9150485875051465343020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 765696607303057434) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040845503) (lf 7674584207470803320854) (lf 16040845503) (lf 16040845503))) (node (node (lf 10470203538) (lf 1035951068926492768) (lf 10470203538) (lf 10470203538)) (node (lf 855787295844221098) (lf 1035947767908483124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305037) (lf 6051198663690790535176) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7305793448880598712356) (lf 3522861) (lf 3522861))) (node (node (lf 8117414157133615939724) (lf 8412634117704157593628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505150469) (lf 8265123235300205346880) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118798918) (lf 8781541966586139164680) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 136347495596072) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 126450951569494) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 6272613642368306118676) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 109956800512011) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103496268921569316) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 8560181045397803286550) (lf 3449251) (lf 3449251))) (node (node (lf 270357) (lf 837755296490520604) (lf 270357) (lf 270357)) (node (lf 1432179320012783646) (lf 8486403096093294919738) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 981870487788011548) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649892996) (lf 109958277005384) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841)) (lf 3473785))) (node (node (node (lf 1122439) (lf 102263909990452) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 134701986676744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958565) (lf 792727002838024212) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 1117004865827602439) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 900825483422728244) (lf 12550824099) (lf 12550824099)) (node (lf 712777) (lf 134704134488144) (lf 712777) (lf 712777)) (node (lf 3211543) (lf 7453232287984164061210) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 8264916049926136627228) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 1035930175722405946) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 7674584199774221926408) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 114361558761552) (lf 3342667) (lf 3342667))) (node (node (lf 123705863938193) (lf 94565113888808) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528773) (lf 9150611991234194735176) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 7305604284502109274124) (lf 128108608659657) (lf 128108608659657)) (lf 85770967089180))) (node (node (node (lf 352267) (lf 9329000500) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 8412553061706957799468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448519) (lf 1103464382010146836) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 7674737328758622568468) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 123154362794070) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 981896874993221684) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696389844703002650) (lf 1103503967784779846) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211559) (lf 891813892027105312) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 837755299711893532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 900825485704495168) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 999895883427069960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539291) (lf 7674737355146901635140) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 981886979388424232) (lf 12013838499) (lf 12013838499)) (node (lf 5436416009) (lf 8412724216084984234060) (lf 5436416009) (lf 5436416009)) (node (lf 7315742797) (lf 7010510422517748121612) (lf 7315742797) (lf 7315742797)) (lf 1035913683047514123)))) (node (node (node (node (lf 1335443) (lf 126452897726504) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 112155958018088) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1117019159478976596) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657385143260479568) (lf 7453160227091591118868) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7527046280383705464964) (lf 1116994971229945914) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 1103472079396962336) (lf 114912724066449) (lf 114912724066449)) (node (lf 140753462083774) (lf 792727002972241942) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1117018059967332404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 8781695104366632828964) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1008892084881096732) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 1116998268758081600) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 94567328825388) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 126450683002920) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531386436) (lf 1026940568922259546) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1026930675263766600) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 9150566939844758159404) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 1103509463195516966) (lf 6376054855) (lf 6376054855)) (node (lf 3227913) (lf 6272613645666841002010) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 85767544438812) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575599) (lf 8412634134196832010298) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 7674521149379438624776) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522881) (lf 7674737338654227218470) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1026930672914841672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 5903633720499123699724) (lf 8121032807) (lf 8121032807)) (lf 3375485))) (node (node (node (lf 1122313) (lf 9060384820) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 864785690750517292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1103503963624030216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007269) (lf 936845489449074708) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 9060401236) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 981890277923356724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 794709) (lf 134705745100904) (lf 794709) (lf 794709)) (node (lf 3244315) (lf 7453250302382673575962) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389089) (lf 981886980462428218) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779)) (node (lf 3539277) (lf 909834888680128580) (lf 3539277) (lf 3539277))) (node (node (lf 1008894837821505680) (lf 109955995041832) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874311) (lf 112155958083660) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 8781343810401557757964) (lf 128108541542600) (lf 128108541542600)) (lf 837755301926486044))) (node (node (node (lf 1400971) (lf 136348770959412) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 864785692092792876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 720657312494387220) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 792718206879088662) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 126450683002891) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 123151745450036) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 5460866824533992112136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638235) (lf 864776896133988380) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 105558888316992) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 936849886690279432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761))) (node (node (lf 15235080355) (lf 918839882200645672) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 1117004865827848268) (lf 128106595147973) (lf 128106595147973)) (node (lf 892973) (lf 828755799320117260) (lf 892973) (lf 892973)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 1106053) (lf 9328558120) (lf 1106053) (lf 1106053)) (node (lf 24741763391523) (lf 1026926274868150312) (lf 24741763391523) (lf 24741763391523)) (node (lf 128107132035269) (lf 7114244180) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 7453376395475658784780) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 102263641767994) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 134702523645972) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 828750302432985110) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 1035947767908483083) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 119852807929908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867210) (lf 7231754255613330292744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 101166882258980) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 8043681221830785957916) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 1116998268757901376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 7453367386077380771848) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424613))) (node (node (node (lf 872488965) (lf 136347495235595) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1117004865827602472) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1117012562409111638) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 6125012668180596998164) (lf 958563) (lf 958563))) (node (node (lf 385031) (lf 105558888153099) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1035922479140995116) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1103509462792863776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 1044931880640380950) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214780949) (lf 126450951569419) (lf 2214780949) (lf 2214780949)) (node (lf 12953559197) (lf 9150449853951027707962) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 7674512142180183867400) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 909823892892762150) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 981870486714236956) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 8412634141893413404744) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 1333122667058069512) (lf 1035947767908483112) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 112713566560397) (lf 1117015860944126048) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 828752501322055700) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 112155823800331) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 1116987273641803820) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167561) (lf 16443179184) (lf 5839167561) (lf 5839167561)) (node (lf 3326221) (lf 6125057707475405668378) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 1035913683047612444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 1008908577555513402) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564942032) (lf 792721504474497032) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 909823893161197610) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 900814488306286632) (lf 6509830173) (lf 6509830173)) (node (lf 927851487757353094) (lf 981894677043822664) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047258185) (lf 7453160222693544607756) (lf 7047258185) (lf 7047258185)) (lf 3506557))) (node (node (node (lf 900799099506311300) (lf 9328836660) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 981879282806980652) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 936849887495585812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 125353386082388) (lf 11879587985) (lf 11879587985)) (node (lf 12819308711) (lf 109956934729780) (lf 12819308711) (lf 12819308711)) (node (lf 794697) (lf 134704134553680) (lf 794697) (lf 794697)) (node (lf 3473693) (lf 828753601639006240) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 85767678754844) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 1116994970223198266) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 7305676339897124077576) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 891820490707484740) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 123151745187880) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 1117004865827668044) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133265261609034) (lf 7305631306099873546252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771235786780)))) (node (node (node (node (lf 1597573) (lf 5637472267) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 109956800512040) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747652) (lf 1117012562409111636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960527) (lf 6051207677487115059220) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 102263910219834) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 8412616112101741101100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 134701986791446) (lf 5436448785) (lf 5436448785)) (node (lf 1810621) (lf 8560009908611962896406) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 1026943869403299936) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 7114244148) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 5534689829625983565832) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 909823892758544420) (lf 3440941) (lf 3440941))) (node (node (lf 6936696433977169445004) (lf 9150485866255372320796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55530505183301) (lf 1035933474257289280) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 7674737322161552801800) (lf 61029942616103) (lf 61029942616103)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 837764097751072812) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794660253702) (lf 125351037141032) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 981896882577490058) (lf 1035953265466703958) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1116998268757737483) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 134702523777060) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 7453367393773962166294) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 136348770959466) (lf 270359) (lf 270359)) (node (lf 35738356244527) (lf 8043681238323460374586) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 6124994647185017716744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 891813892429758502) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 85769021210652) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 981894675970031688) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1044962122311188646) (lf 7231790286609372577804) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408249))) (node (node (node (lf 188423) (lf 1116987273641295883) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 123152416636968) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 1103464381204840456) (lf 130306155323533) (lf 130306155323533)) (node (lf 134155586912434) (lf 828753600833699860) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 2214731789) (lf 1035940071326973963) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 981886979388424244) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 134703463399494) (lf 8120967255) (lf 8120967255)) (node (lf 3260687) (lf 828753601236353050) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 7084324429206577840156) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 981886979388653626) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 6125057697579801018376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293511) (lf 1044936280029069354) (lf 3293511) (lf 3293511))) (node (node (lf 123705863954589) (lf 981879282806915112) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 9150593976835685220424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 6272586616372495335436) (lf 8121032745) (lf 8121032745)) (lf 774704906874748956))) (node (node (node (lf 1138699) (lf 125351036878859) (lf 1138699) (lf 1138699)) (node (lf 1351139264859291684) (lf 1116987273641361452) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7449731143) (lf 96766419492876) (lf 7449731143) (lf 7449731143)) (node (lf 136905574121656) (lf 7305793440084505690132) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1204243) (lf 7114227723) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 1117002666804314164) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 1103492972131467326) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 891809493980594208) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 1035913683047710748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 891809492369981448) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440987) (lf 7305793463174249873470) (lf 3440987) (lf 3440987))) (node (node (lf 3422871587) (lf 900822184887795752) (lf 3422871587) (lf 3422871587)) (node (lf 4899512329) (lf 112157300277324) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 6272640659568023879692) (lf 1941613) (lf 1941613)) (lf 1008892084880637963)))) (node (node (node (node (lf 1204363) (lf 123154362794024) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 109958276907048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747592) (lf 1117015860944044116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 828744804740546580) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 1035930175722176523) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 8043699245025388494892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 909811794976522266) (lf 123709085573325) (lf 123709085573325)) (node (lf 17181819102) (lf 792724803948953622) (lf 17181819102) (lf 17181819102))) (node (node (lf 10000416900) (lf 123152416636939) (lf 10000416900) (lf 10000416900)) (node (lf 855787295844221082) (lf 1117012562409111604) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101304989) (lf 6124985639985762959368) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 7674728330355460833316) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 9150503880653881835548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 981890278997311552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 7674755336560062316552) (lf 131407277777123) (lf 131407277777123)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 94567060373548) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 119852807929896) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1117019159478976598) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 792721505279803412) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 109960223178824) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 1103509463061299236) (lf 119860928987282) (lf 119860928987282)) (node (lf 3482023) (lf 7674755344256643710998) (lf 3482023) (lf 3482023))) (node (node (lf 172041) (lf 864776894657396764) (lf 172041) (lf 172041)) (node (lf 12953575611) (lf 900822187169611834) (lf 12953575611) (lf 12953575611)) (node (lf 6510223393) (lf 7010438362724686807048) (lf 6510223393) (lf 6510223393)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 8191020978444014092300) (lf 7047274597) (lf 7047274597)) (lf 3539321))) (node (node (node (lf 1237127) (lf 105557411659787) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 134702523547656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958549) (lf 101166882127892) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 1117004866834595916) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 918839882200645684) (lf 12550824083) (lf 12550824083)) (node (lf 991319) (lf 114361021456464) (lf 991319) (lf 991319)) (node (lf 3227927) (lf 7674593216869081333786) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 8412490002516081475612) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475368992) (lf 102261695627322) (lf 21475368992) (lf 21475368992)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 127555698294888) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454621) (lf 1116987273641295912) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 1035937872572366920) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977)) (lf 85765396856843))) (node (node (node (lf 614411) (lf 136347495333895) (lf 614411) (lf 614411)) (node (lf 1351139264859242508) (lf 837764095804915756) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14966989007) (lf 1103466581033435156) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 7674755343157132083220) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 123154631229526) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 1117004865827602484) (lf 104465551376534) (lf 104465551376534)) (node (lf 12765696389844702937114) (lf 1103509465343000646) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227943) (lf 1044936279357980704) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 9150422815860589019164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 1044931879700856840) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 8191246189211708604484) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 1008908577555300392) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 9150593979034708475980) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 7305658327697637818380) (lf 7315742765) (lf 7315742765)) (lf 85769020735499)))) (node (node (node (node (lf 1597587) (lf 126450682626059) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 981896874993221672) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 136347495776340) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317522370664) (lf 7674521155976508391444) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7527046286980976582794) (lf 1116994970222805003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 94563772039212) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 96767761621024) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973728446) (lf 101166882144278) (lf 15973728446) (lf 15973728446))) (node (node (lf 2080563219) (lf 1035953265466703883) (lf 2080563219) (lf 2080563219)) (node (lf 12953559227) (lf 136347495776308) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 7010429355525432049672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 792727004045983782) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 1026906483659014172) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 918844280784126024) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 981879282806915083) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 7114244136) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386380) (lf 9150612001129799385178) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 679987) (lf 7453205263087864905748) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1026930675532202056) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 8412724198492798189612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054807) (lf 1103512761730449446) (lf 6376054807) (lf 6376054807)) (node (lf 3293449) (lf 792721505682456602) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 85767678656540) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575583) (lf 918836585679126586) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 8191029983444245594120) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1116978477548781596) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 1035937872303800392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274569) (lf 6272568601973985820684) (lf 7047274569) (lf 7047274569)) (lf 3391869))) (node (node (node (lf 2751602697) (lf 5637570571) (lf 2751602697) (lf 2751602697)) (node (lf 783720904639398026) (lf 900814488306352172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1103509461182251016) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1071953478270435348) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 5772050443) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1026926274868150324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120868937) (lf 127555160989800) (lf 8120868937) (lf 8120868937)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 864776894657495068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691323553) (lf 9150566947541339553850) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 936857585956028486) (lf 3211601) (lf 3211601))) (node (node (lf 1008911880453079196) (lf 112155286732840) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453641) (lf 981896874993287244) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 6051252709085342334988) (lf 136355080093896) (lf 136355080093896)) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 864793392365174842) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 864785692227010604) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 828747003898052630) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 136348502523990) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 125351037141044) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 7305658340891777351716) (lf 3408169) (lf 3408169))) (node (node (lf 103914386186389) (lf 9150449837458353291292) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 981890277923520576) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 999900281473581064) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 7674755370644922777670) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 105558753935400) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 119852807929940) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 7453250294686092181516) (lf 7315693645) (lf 7315693645)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 1138821) (lf 109960223064104) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 105560230330408) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 136347495612500) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 7674737324360576057356) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 102260219002891) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 900814489111822380) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1103509461987557396) (lf 5436465229) (lf 5436465229)) (node (lf 2007229) (lf 7010483406417541988374) (lf 2007229) (lf 2007229))) (node (node (lf 3557007381) (lf 119853881704459) (lf 3557007381) (lf 3557007381)) (node (lf 11585104749883086422042) (lf 123151745466420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867162) (lf 7305541231908302716936) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 855780697230000164) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 8265042150715703230492) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 981890277923536960) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 7674728314962298044424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 136348770959400) (lf 1409359877) (lf 1409359877)) (node (lf 10846892702916925472774) (lf 5772050472) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8043708269824413548682) (lf 1035951066443415638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 6272586620770541846548) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 105562445103168) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 94565114216492) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 96768030056484) (lf 5839167571) (lf 5839167571)) (node (lf 17249018049) (lf 891813891356016662) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675913) (lf 1117019159478976523) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 7527172404258653405242) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 8191020976244990836744) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 936845490657034278) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1008892084881113116) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 918844282260521032) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 792714907673067532) (lf 131407143297191) (lf 131407143297191)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 94567060553772) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 119853881704488) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 9150621013826612281444) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 8560027921910960783380) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 112159514869836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 900822184887795764) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120885333) (lf 12349472891) (lf 8120885333) (lf 8120885333)) (node (lf 3162383) (lf 792723704705744922) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 85769020833820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 1026922976333430842) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976714698912) (lf 828750301493461000) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211591) (lf 936845490925469738) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 918828887084204072) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258153) (lf 7674521151578461880332) (lf 7047258153) (lf 7047258153)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 119852807651339) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1008900880973856812) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 747674511809495052) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 999900282278887444) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027071633) (lf 125351037141003) (lf 14027071633) (lf 14027071633)) (node (lf 12819308695) (lf 981894675969933364) (lf 12819308695) (lf 12819308695)) (node (lf 991329) (lf 114361558327376) (lf 991329) (lf 991329)) (node (lf 3490077) (lf 7674593220167616217120) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 981870486713958428) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 7527172407557188288576) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 101166882029576) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 936857586492899398) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 125351036878888) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 1008918473160179788) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609002) (lf 7674566187574735667212) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 85767678558219)))) (node (node (node (node (lf 1204359) (lf 9328820264) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 109956934729768) (lf 29140078338053) (lf 29140078338053)) (node (lf 936859236700815496) (lf 1026943867054456916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927727) (lf 6124994653782087483412) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049477) (lf 981886979388424203) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 8486403088396713525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 134702523662358) (lf 6510223433) (lf 6510223433)) (node (lf 1153055660864929980) (lf 6125057705276382412822) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 46732801122309) (lf 1026943867054456843) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 136347495612468) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 5682263782215928414216) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 936845490522816548) (lf 3457325) (lf 3457325))) (node (node (lf 8117288054694580748428) (lf 918820091528314908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 105560230510656) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 8191246156226359771144) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 126450682986536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 125351439925334) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 6051252713483388846100) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1035922479141011500) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1103489671851704356) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 188425) (lf 774704900767809564) (lf 188425) (lf 188425)) (node (lf 35738356244511) (lf 8265042167208377647162) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 6272568599774962565128) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 909828290939273254) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 1116978477548617756) (lf 12819112095) (lf 12819112095)) (node (lf 1026930679425286276) (lf 1008916274136907848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071984270166769830) (lf 7305577262904345001996) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424633))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 1117015860944044072) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886822541) (lf 1103469878763061256) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 7305658332095684329492) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 1035940073810214988) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 102261695397940) (lf 1466531) (lf 1466531)) (node (lf 794711) (lf 134703731834954) (lf 794711) (lf 794711)) (node (lf 3293455) (lf 7231871359099246788634) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 7527046286976412385308) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369022) (lf 1008908577555529786) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214430625952) (lf 792723703497785352) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342663) (lf 107764488994884) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454623) (lf 1008900880973791272) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 792718206208000012) (lf 7047028777) (lf 7047028777)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 126450682724363) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 837764094328520748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180968632) (lf 7453367392674450538516) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1812127763) (lf 136347495596043) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128038) (lf 112155823800372) (lf 104465954128038) (lf 104465954128038)) (node (lf 52232909840411) (lf 1103490773510832196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 936845490254381088) (lf 3309861) (lf 3309861))) (node (node (lf 1279039888305635348) (lf 85769020932124) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 909823890879496200) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 7674728344649111994430) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 102260219002920) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1117004865827684428) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 792724803277864972) (lf 893035) (lf 893035)) (lf 1008892087766876188)))) (node (node (node (node (lf 1335435) (lf 125353386082344) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1117002666804314152) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249731208) (lf 125351439925332) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407076245678) (lf 7010438369321756573716) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 102261695397899) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8412634126500250615852) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 909811795379175450) (lf 123709085573321) (lf 123709085573321)) (node (lf 17181819070) (lf 828753600967917590) (lf 17181819070) (lf 17181819070))) (node (node (lf 85771907383428) (lf 1117015861950873696) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 1026943867054456884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 6272559592575707807752) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 7674737337554715590692) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615890572) (lf 85767679016988) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 9150566950839874437184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 8191291192222633558024) (lf 128108608643271) (lf 128108608643271)) (lf 3506539))) (node (node (node (lf 10000343173) (lf 94563637493771) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 123151745466408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 136347495776342) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 828750302298767380) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 109960491614280) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8486484153190006341676) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 134701986922534) (lf 5704818709) (lf 5704818709)) (node (lf 3178761) (lf 8560226081394077073430) (lf 3178761) (lf 3178761))) (node (node (lf 270345) (lf 900805692213231644) (lf 270345) (lf 270345)) (node (lf 12953575611) (lf 9150485882748046737466) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457250336) (lf 7231799291609604079624) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 981894675970048072) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8559955859918876213260) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 1368199) (lf 105562444922932) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 136347495776296) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 1103489669972656136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 855780696156258324) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 105558753935412) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510256201) (lf 134705074012254) (lf 6510256201) (lf 6510256201)) (node (lf 3277079) (lf 8781397861293667696666) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 1116994970223034426) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 792724803009429512) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 1044939578966605886) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454609) (lf 102258474123304) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 9150620998433449492552) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 7674539165976971395084) (lf 136904835899593) (lf 136904835899593)) (lf 85771235524636))) (node (node (node (lf 1155211) (lf 136348502523956) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 9150422824656682041388) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 693635714730115092) (lf 16040730831) (lf 16040730831)) (node (lf 1007725) (lf 5903651740395191353366) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 125353386082390) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 5772050484) (lf 16711688377) (lf 16711688377)) (node (lf 12765696388194831515674) (lf 1103512763877933126) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260711) (lf 6272640672762163413028) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 7379562406379015110684) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 918839882871832640) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 882806691161735176) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 102261695397928) (lf 11476983971) (lf 11476983971)) (node (lf 7047028745) (lf 1026932872340865100) (lf 7047028745) (lf 7047028745)) (node (lf 893029) (lf 7453232280287582666764) (lf 893029) (lf 893029)) (lf 1116978477548142599)))) (node (node (node (node (lf 1597603) (lf 9060565032) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1008918473160097832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1008926169741606998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317522370640) (lf 8781325800401094754324) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7527046286980775231620) (lf 1116994971498381370) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 981879282807242796) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 134701986873376) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105593) (lf 882802294054748182) (lf 2105593) (lf 2105593))) (node (node (lf 10256777031044682629126) (lf 125351439925259) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 7379562422871689527354) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393488019486) (lf 7231790284410349322248) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1035913683047972892) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 918844280918343752) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 136347495612456) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124496039062568972) (lf 1117012562409242714) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395718072385586) (lf 7674566191972782178324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 109960223342664) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839052823) (lf 134701986955306) (lf 5839052823) (lf 5839052823)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 981870486713860124) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 5903651732698609958920) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 101166882308138) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 94561490010152) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 109958277021768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 792716007184711692) (lf 7047274537) (lf 7047274537)) (lf 3416479))) (node (node (node (lf 4899282953) (lf 9328820276) (lf 4899282953) (lf 4899282953)) (node (lf 837765199746654346) (lf 918828887084269612) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 882806691967041556) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 119852807913483) (lf 10805715081) (lf 10805715081)) (node (lf 12819308723) (lf 1116998268757737524) (lf 12819308723) (lf 12819308723)) (node (lf 696393) (lf 134706147754094) (lf 696393) (lf 696393)) (node (lf 3326235) (lf 792723705108398112) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 900805692213329948) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171377) (lf 8412724206189379584058) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 999907980739330118) (lf 3244369) (lf 3244369))) (node (node (lf 8265006124671624773776) (lf 5637570600) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7047028807) (lf 1008918473160163404) (lf 7047028807) (lf 7047028807)) (node (lf 136355080077512) (lf 6272613637970259607564) (lf 136355080077512) (lf 136355080077512)) (lf 864776899690758172))) (node (node (node (lf 1155085) (lf 900822184887795723) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1103473178103300116) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 6125039690877872898070) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 136347495612427) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 126450682986548) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 5903588682303826657288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 7453232293481722200100) (lf 3424553) (lf 3424553))) (node (node (lf 103914386186381) (lf 7527172387765978988572) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 1008911876090396736) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 7231979435594699227144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539297) (lf 8191291226307494019142) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 105558888153128) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 123151745466452) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 101166882062348) (lf 7315693613) (lf 7315693613)) (lf 94560953106443))))))
set_option maxRecDepth 524288 in
private def p26309 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f063e186788d5b1f0433c40038d5a000a355c6ab0005428e0218110a0a3195c82847358ce61cd2825c1af2095401603d90049fff01ec7ff500180f64002337c6590cdd3ec602c8fb0884f01f4213409f80ee027a04dc0770135160632d8580885301f4214442d80fa10b211bc057046d098e03d826284b701ec12d425d80f609727cfc07b1f3d098603d82608cd3196433443c780b20f1a035c05300d5026603b8098812f01dc04b409d80ee0272091c055024515fe32d857e8b0f196c2c345838cb6160a2c2c65b0b09019e02980668cdb19643364f8d80f23e320adc07902b5056603c8158879301641e443cb80b20f2a7eec37b1fb93f0601c8fc0a073038c81c50a18d421a3a84fc6030d1d348e69181671a111c3e38d818f8f4a1c3a0c6c18f0d1a06327cac6a906463e5284ec60708a1426e01a80d71f953f4e29f8fd2a053060c01e8118879b01641e6472d853e068c17e902906661bd637a87ab0e591d4e39887529fef00e47fb509981b60b1284bc01d076142560d680c6a127007c1d8509183de0882847c1ef043d1c1638282549f4301ec7d046cd80a600e403340a98d9a02a2846c0391f99422e2018066a11303a423980c6a10f12ac7d4508581d2420e23a80c68d8f1b1c044406380aa048c0048062a103031c00a8122a0ff0aac162507d8e8a1ada836c04b00ea1ac4836507b8f4e41e639e873b06a941de07490748ea31ee43a8507580f60a94063442b80fa10aa217c07d085d41ce02b82a7018d40c60d18071206141c605980c505813f6e7ed80a8a0df02cc162506d88be012c1b883dd07751b2e05486cb0d760182368c6d1015141ae05780c1058110862f18420a0d30bf4199425f84be08a27edcfdb04591cbe3cd872ea0cf030416246d58daa1b6a832c2a905dd40ae00180a920561aaa831c0550376048a3a1c7ab0e851d3e398874e8d8f1b1c05446c98d9202a2816c2fd015240b40a2506180864132128c2fd04a11cd6255851d09e51bfe06090608d671acc37f47198e321ec439a83548e471efc3915061815e0b123b0c0e505891b163b087310d890f1602c847306e60f1282fc0430229417615382c492df2684580810912dd2686083810b1341416e33290598cf21eb43df87bc8e031c6c3d28700a0af02bc05d90368f5f1ec43d747638f7e1d8a82ac65705960b62829c1d506d1414616582d680c7037c031503181de40c2827c477018d410606b9040a09b07bc10d4fa38cae3e8a825c35b01be07627d1c2cb1f451c16054902b0e0941260f58591045d411e3d586f48d771eac35d5031809a02a4818811e9f470b5c80a83028e431f2439047a98cae0b5c80c86648c7f18fc33c8fa30f5140ee039804f03d640ec12986f3208b1ee43824fdb9fb61bd2821c04f20751ede0cd81650152021c363c6c70f6e1afa820c077006a025a358c74f01521ac4368503f8d9602a281ec0a907761b2c3a4c7ab0e911be637c87770e9940ee0f58228a07300e47e45037806e018a81ac07d206711c406346d58f561b52818c6d51fb71eac36546dd8f361b72378cfdb0de140be3db86f08db31ee436c47458f6e1d12816c6d920571ee4364415d80f205727edc7b70d6d088e03d82228f2301f47ed46af8d5e1be2367c7bf0f21097e37c80a90d5e1b3a111c2af04bd087610e800b044540a60f5822680d3014c03447a38c3a1ad635a87a2a04f01641b983c8a04b003400f821a80cb00ec03247bb8f7619e20afc07902bd408e23f8544a02b4054390502183f207ec326501f811a116a80ec13f02dd40663d687178f7e1c5a353c6790a6e40643de466b8cb21a9c17b866aa03707cc01050198f7e1de280bc71906a21ace3598734a02b1f2438a501385b207d633c81f50e311dae3b587c90dc140463e4876aa01f07542a7500d8dc6402e3d88718a013006c00e8564a00f145c04681d3032540160ff82b104b9400e192868ea0030abc12d4fff855a09727fec009003a0eb27fdc315063201ec0f882af04b93fe619b83149fef014c07080629f730dec7dc4ff580fa11e41bd842e9fd33fa46cc83df1b193fce18f83189fe302bc059852c8e571edc3954fef8d463fb6191868e9fd702cc06181da9fd30fc41ec8d909fcf01641e246d78e961e6c36b4fe58b2e19327f1c0b9017e00827f0c5f70ca615c47efc6790f0a07d63d887c083e707cc0fa864c9fbb016423c83c49fb711ec2174fd98906031a7ebc0f709693f5628984569fa711d47e8c1b10a5919be353866e9f9f037c0d681da9f9b037c7e5c05300c5078e289845a83bb078c05781dc9f93014c20580669f8f181c3474fc58cb219ba7e1c6590cd53f0602980e100cd3efe029840900cd3ef60728fbb86c60b127dcc07d08f2109a2a1c5430a821a3a7dbc53d0a721a3a7d9c07d06ea3eca7dac05308e610041e3406580a6038c20380649f67110423884269f6311cc20083c49f5f19e41a787bd0f7e1cca7d6c517064e1a3a7d5c5170d1d3ea6339841b0be63e9e2788fa58cf21dac7d1c7c90f753e86158825e9f3f07dc12d4f9d8ce617cc20d85e89f371944332856f0f5a1e0e3df87829f3309b47cbc6790e1e1e943e14f958c0e3e4e289868e9f2319cc20d84f69f1f125c24f80c69f1b04040ad4f8b8bf6188a7c4c6730a3a12ac2784f878bf210ea7c2c5fb04d93e0e244848f17e9) (q (ReplayFast.packedGroup 6 0x193c482850d1086249433886289087249427c876f0f1e17b418289110c9e2414291807500e617a430486948c9f193c27c87730e521dbc3c7818f0ee224942f79103123a233430288a91085233633986288c9f19cc27c8771060a244428988cd11d617e432a87c28c5318a42fd85f710862474493865b0d1d18a603780730c521a3c327892780e201cc18f9110915313e43b7818f112b01bc03982708f2f0c7c34741cd83a60734063464f84e2210a27cc305122213e432789050a461e5a437c10d02e5207624285448fe70adc34c47978d321a5415b861708ee1512372c78f0f81193e03880750c9d13e603880750a1a2072182c07100ea13e437283050e4e1dc443743058dca13e418287f30a2e1e5a182c6e509f201c403a830511524414370901110df17e4466850f103b193c48243058dca13e40388075060a1a6428d881d0dc2404427a89050a1e1e5a40ec07100de05cc437810d11d51e5e2fc88cc8dcb13e449386e5112a20743f9879700e201cc32d910710863fbc43788a90596441418391138e421b82883c5fb09f11b9627c8797220e247432d868f063e1b92883c5f709f1207627c881d124f17dc48e481d89f21e5c32d868f064e1b962fd884289f31e5c27c91151152444c44a892700de01cc883831f0dca210c437818f04e6081c40e5113a22619d40388073223144560388073222a225433a886f0cae445a88cc86f222f1eec1658721060d44563cb84f9063a249e347865911d61364493430580e201cc1958305066e2252327d10111d518a632787c289f313e488a87f289f313e4454807100ea441437286e10dd21d5c8089117120a19cc27b86270cf113e603880750c52225419b86990a364464482850f09f613e44668c97192a3e1c884511980e201d433984f50ee2444c3e1511580e201d4288851711d62414466910122121d5c3b746298cea01c403a8073222a0c14183832b0c521a643e087bb0a361d5c80884f5120a445e884850f119944563948679222719544755111912a21bc887c2cb060d442e0f8825c8f2f17b43cb910b22122334301892522062472884c07500de4422885c5ed00ea01cc3ab89250ce217ac31287c0a20701d403991028f2f17b403a806f0f2e1e3c3ac910b0bda180c492891d0ce2194c3e0510d8f5e1e4a885c8cd2213122c21e510580e201bc882510780e201bc19087f3220b071c0b851038aa617aa880c4a909ed05b6038807500de05b421e90ff8eae1b9287ec07701b2031a87dc009043543e60208098a1ef10ac217837503c543d60218220a0fb0dc41f183bb20fa0182841c1b101ce420a879c65b04413d6628a81969c130f841f68f589c0b38242c88e04a1e300d404c50ef855611dc30b50ed836603e40ac50eb8c0e11622a6c4ff1f19151e2a6867f0a8d43a60708fbf80763efa873c0cf005e10e404450e582b205740808504a1c700f408a50e181d20b0286fc02900c14376276852c8b43168432650db85520b0a833d06703b10dfe171837d86fe0df4326502d80e60a6c816470580e60a6c17e8704a1b30aa41ac90d2a1af0de41d643c788e60f1a147c285051d43560d68122a1a703a416250d187f60f1a867c53f03c143360708fdaa1970aac15e509580aa4252864c0e90941431e1ae82a90ec1431615481bd21093f660de8fd8a18714d424850c186f20eba85fc47f07993f6615b8fd8a17b11fc1e550bb88fe3f9a85cc01b022942de1658300a16b10e40434fc981c63f22859c4731fcd42c6399834e8513166c1e6428785120a1c34750af86e63f9a856c74108620e5a855c373079942a6008821a9c3704d470d50a78d76018270dc12f1c35429601c8fca889b0db41dd428f889a026a145c28f0d160a2a845c5f70e7942260c38096a0db404427850498af6087281dc373075d40de33c873b06a10de61bc83770c9940c634f8fc29fd3037c7edc0371f953e8e82b81229f0f1d643e147c981e2048a37cc6f907751b1e03786c684bf013c12f47c7809e3f6a3dbc0cd0f6d1f16233906c8e5b013c396425180e60942210c0750841148623785208f7f0a7c81847bd80a241223dcc5b31fd11ec602c908a8f57016484447a5853240ea3cec6751f451e6e021821a80c3012c03045e98ce217a22f5c6710bd5179e33885e68bcb19c42f244f58ce613d2278c67309e105160388144844f013c113408980de0222129c07304a5051e0388146829301c40a443bd80a20ef21ddc05107750ee602883b8877f01441df422b809e08aa117c04f045d08a60278228845b013c116411f809a047a20fc075083d021e03780868f2b122c7c342db8cae0b6a16cc65705b10b7632b82dc8973195425c42d78cae0b5a12ac07304a919963288664860319d418044f78ce613da279c67309e50c1e33a8306860b19d418243038cea0c0a2b8c6530ae115b6329856c8adf194c2b7478d80aa40da3c2c7b10f191d9e3d887668efb1ec43c2473d8f7e1ef2385c7bf0e15000e3d580028e771cf439d47298e7a1ca238fc73d0e3d1c4e39e87128e071cf438146e98e7a1ba23b8c77d0ee11d963be87648eb31df43ac46e78efa1b9a3c7c7a50f291d5e3d287568f0f1e943c347778f921e3a398c7310f391bbe3bb86ee8eeb1e6c3ba46ab8f721aaa3a0c7b90e811bb63dc86ec8cf31f1c33c47c38f8a19e23dec7bd0cf1) (ReplayFast.packedGroup 6 0x343490d812d1a21486e29f921987b23492271c52f09c5485e1ea8d86a42b154c2f8856ea427156c2c045dd8bbe17742ad85848f6f01c43db52118af643d2907c71705b9138e40a84e29bcb483c76081671bc9483e0b481631ba5138e27184cb11f9482e303809508b5405e1b8841e99ff1c5c16b4cfd841a4142486c1651a1d23de47b8cff02ce34fa47bc16902c633f2472d01720a922e63028fee8cdf0bdc337486984422186302868e902b205433588b9090a01640298005002222d4430841511ca16cc2eb82212415218643484cf10c12396242805900a610542eb890d11ca130c47b520b841a02b405e82c5090a0164029840f070e32ac7f052098e660d52746d13d1a57466c16b48b9817619ac05681e100aa014c0078005117220546958e8d025a04cc08a8d0c9d1b34ac0298d4b241239fe34f86689a57015c02a812f026e39fc745823d24123a3245cc66b015a22e40028011044202f402a8053001e20549058115058a483468981291a55483609a8e42902b20542678810a41702f4056805500a6003c0028239022a0b14747cd310252346245cc0050022088445c8e8f099e2054434820d1219482605f80ad241134b602b805500a6482c69681351c1d482e02b8053025e04a468a48b980ae015402988b89d1f0014008822100ae0154029881110c223dc10688b99a9a04bc74748b5917223cc27288b49173133c26988b8a413175c2524f5fa1a63d7a69ec05900aa014c69e84bf1b1d481e25f88b4a40b003c0028114a407078419281daa2470c9c8915201817a02b416251ff847a3b8a779c5110d1d3a9e02c805500a63a9c6bc812b1de547f63028586a3f7156c2d651f9800a004411051f7817e02b425251738d0e45ca8fac26304ba0b348f9c31f062947c61b683d3077147be1508228a3db0eec0538228a14f1244853875ea3b700d48ed51eb86ea109a8f4c4ff02bd3eae1908faaa3cf13bc0a451e5834203bc08f51e381b205e404b51e1870619328efc299045d477602283b0a3b7035c033411982fa04628ecc32703263d648ebc0f302bd475623e83830851474e0e691b8a3a31f043c785e4a39f1e3c3b75125863a44928e6d1cd020e042c4ce51cd92d6042457e51cba3921f4c08587e0a3930424083885aa103015484051c780ae08dc00b80c6a38b1eb43c1856ca3871dac0b851c1863a1a3a8dfc60108753fb63548feca37b00dc03442db8c760b6a8ddc5530ad946e628a854aa2fb0ce48be50538d1619f482951b7835e44ca8d4c68b0d12064c0c8803d01353e1e2ad91a8923b402c3be891d05b11e567c38794a36b182c2aa85e4a3670c9c30380950521401e289849d011a401c3458456a3630e7c1d38020a12f002484b51af8082027a8d6c203232b195c8ca51ab8efa1e82494c9290b7e209a8d4c5d30afd469e19586969d5f1544329863e9b8f01f403c85110a11370e7578dc70866370a757c435086e3aba8d2c4990a9d468e08184b8a34301dc00a800700f204540ca519f8a2e115a8c8c50d2321467603b807b05220a2c3029166a3371e1c38d518d864a01dc03c918ca333402c82851979c5e05946d05119a23219e28cac1f520a141663289058a327154c2b7519180fa01e429185089d7701ec75d919102ca059c71951919d7601dc03d8da502c6377a82cd059231f1734332518d8a2a07540c9518b8b6616028c4c41b0bc9461e2e3856ea30b106c2785183a3060424083885ea3071f5c08587e4a30301dc00a800700f204540c6517f8b8e209a8bec6a30d3145ee2ca864ca2f3195c43d5177890a45d63e086b50c3545ce8798292a2e31e8c3e0516f8f821e1c2b64ebb80ee01ec03c8dcd1d7605a4713516d8f1e179a8b5c29122d302dc05582c4a0fb119c83e5167800e005c11051658dca179a8b1c7c10d6a187a8b0c6750e79453e33a914ea2bf17e43e1515d894a115a8adc2cb2025375e0b481631bad456605b80ab0581455e3c1873d0c6615ba8aac2ad03ee08da8a9c2a722954546020809a84d3195c38b873d04d20b728a7c5f504961eec390830083ff07f40ff864ca29b19340ff8318a29707bc11b50d186e643421dfc46906e216441df4ecf9da610dc767514981ca451e0d780c6a28b0d8c15f514381ca45060d880c6a27f12041e5513d8bee447289dc4a909e544e621a84331b59443688685e69c3f187435a87b29c23386c09a812f1c22178c70f5137825e366a0a2c1a101de051289ac4a91f5144ce03d82af018d44c607f815ea25f15ec110512d808e0082895c6a10d2944a62b0864c86630a6c0f5822f0dea0cc2893c0c5016608dc0058066858f0cac1238312857f0b1c05882bea24b0cd41668312a247145c04a8196a24344844f585c7163544862e685c313cd4316862836aa23f16fc30e50c5a18a153a88ec5510add04660798158822704640048112a237175c33451198dd205ca88ac77d0f250ece32b87c087570eac00683b2a2231f0435a8622a20f037404d49278eca1f0a492c5f12205247631d856c922317e488449058bea1eec3bb85e891f71f043c785ea8e4b1c94805905491d707541b348a98a2222a2466c6e70f8522a60aa85069087157c010475d8e821d72327c48b0bf210f2314c62d0ad913e62af855d00410c1618286a1122223ec26188ea860b0c1448884f90ede1dcc3b8818f0e52))) (q (q (ReplayFast.packedGroup 6 0x41343cc87130e1609bc182470ba09a1b3c3cf88030bda182c88f426fa09a1e4c3be88030bda09bc41586050c0e21b442c85530b8e410c2b6426f8e1621e440185ed00de01cc7bf826f0cda08242e8886ca09b1c2c43c85ed00ea46d4881830510da1744302866d1efe20aa821c39110b91c2e40188710e161e4c3d7918f0cbe218a385c5ed00ea01bc03991030bd621b43168605231e1c2c4154f7f900617b403a806f00e63dfc43c82710e1a1c243d78777231e18b42f5470b8f5a1c2c1384fff866e1a5a7fdc3390d2d3dfe17b867d0bda01bc039885504e23dfc0c78737234e0d3a7bfc8030bda01d403780730c123dfc41582710e121ddc2f488709eff17b4302886d10e2440c2e386cf0f3e18727bbc5b9041217fc88e4f758f061bf27b3c01b001208827b2c31506360c7c8024f5f81b242227aec03920990ef61b683bc9d63037404e4ea788fa39ce15886169cdb07ac8ef4e198d421a626cbc5ef0bf217dc5fb4d778b8a35da6c7c3dd07dd36262ad85a89afb03841624d7b863209dc7fd4d799aee2f4c2e68a129aef173c2e58a529ae746ac30e4d69820247a26a3c0d721e125564a789550722254269ec36f0866107a69dc1f71ffd1efe3df8f229a730afc15282929a6f34dc69c894b041a255269cc207041225aa69bc92f128608444984d2780fa015417590210c9a0e0c0104b999a4e2dfc2638b989a4f130c2668b849a3f1904323875da0420a9c11b439587ca10e401780cf08c20db43ae91f10e8e1d243a0875f072a136c248475d87ca10e401780cf0992133c1ca875d0921340e26484cf09aa3052677c07100a212ec0d286b123e1316e0ed8fed03b123ce0358069016600347f348e18bfa15b246dc65d0aa2471433245318a62238426688da8a63136426388f2888f16448f741198a6204641f0805500a60f3c1ec83d31a7634dc2238d3098b3145c0cb48b5896a193208cc129023114f632582f4888f14f46b980bf017a02b486984a1094a0b042238fec8a6314c409a811887df22d41f483ef1f0122d67b983f51eed20a60c3868e8f7f08e478547b9800a42a2355c07303d61aaa298c11900a6016402a81291a71138e1ed9216897b156c2bf44498e3e0b720c2c1851af20fb47b2418587c20f4c6bb411982320f3c009800509c6144c28a83ad001e001408b805900a6061469083ed1cd906161f083d31a3d046608c8c59030a1efc41484bd0892146c1e784bb18b622d225ec05900a61ee428d80551b1a34e46c88531097a23cc62dc5450cce13a447e482980b20f84414418598b60f8408c8c5918b647dc28d83cf00b23964704818519dd33ce332901905b1316e8fb811918b6316402c80531ada0f3c28d818500a60f4c6b58cef9ae614f485041858d0206142a44c5b98b2014c68c4c59879e02fc05e80ad00b2014c9028c5918b6348462583d31a3e434c29e8cef0949316e90283e118b533be7f682c098b7016470c4c5980b231641f08e7298b3016402992191a411efe02c87bf07c20fcc7b3444980b2014c1f087b907b2366208cc11907c21122423c1eb04bd20d62ff821105ba466c2b844498232016402a844907e604bc758482d8532410a224c4e31a4e0464416853f08923a9a29ec0bf015a4872224c11907da138c693882d0a7214f41e780bf017a02b402c84a1089233bc70490d306be3f1c1604449815a0f3c05f84a109c6349c08c882d0a7214f46b984490d1e003c0028835064a044241ac05900aa48040978ea0905b14f41e780bf015a016467983ed07e63dd47bf8d3d0a92061490f453d817a016435483e1105a14f47af482d80b24804414c3f31eb9046627183cf00b2014c08c87bf105a36341f28d8310521aa49008d6c9053014c02c8829017a153c7de8d6c905b1efc02983cf07b20f4c6c3882d0d5248046b8482d9052014c05e854f1f7a35c20c2c00f000a061408848298026001428983ac8f7f01640298d7907b235ea08ccd2709c6316c02a80530a7e0464699812d1a8d04661e780bf015a0464250435787a635b208cc4e31a4e316c08c835700b2014c62c83d318ad0d5e29e8539017a016402983570f7e3edc6b6835f21a51efe0298059017a02b430382c11ad90d5e05e80ad00a60f4c1ab868f0c0e0b046b5435780a602f40568357064e0c941618d6a86af003c00281108233349c2718c5b08920f3c6b981190f7e02f405682c500b2014c1ab47bf80b2014c7db835f06af35d41ef8d6c82330f3c6b98449089611042718d2718b614fc29e85390176016402b805500a620a48e08fb706ae0d7c08c8d691ada355c6a28d311ade340c6a084bf08ce03343df48299a4e0f3c6b9844909c6316c00780051f6e20a419081109053349c1e78d730892138c62d8fb7017a434c00892110896014c0078005022e0c9c12d8d63106a20b441488470caa19d482a85ef03e9358e6818d4f04ce358a6b9c013000a196c1d74c5b879e02f402c80531afa363c1ec83d31b2e362469e8c5b0d52434c6b94d3d8026001422383ac98b7014c02c8d8f07a636241ec8d971a7a316c1e780bf017602b42a484e911fa0bdc0ec8185243f1a3c90ec4490941342e6ca84371a15138e2718815122e1374470521b8c620b62739c3f31ce5349e02980591a4e348470cc055025e38628fbc3cf23ed349e1f080531a4e0f3c45a805300aa) (ReplayFast.packedGroup 6 0x33fe7cd87ad0c7633fa936c6311a551ba62fe87c28dc7195c37186e9201619e4935c63705b149a625584f0a4cf084410689cea4cb084410689d4a4c70c6418a82af04b9498610889cca4bf081c525525d859a0cfc189525b899a301292cc659059a193292bc4cb1539495609182f4a4a712ac54e5251841a32b2927c2cd063549362558c06a497084410689c2a03f145c80f52498caa1cf2923cfdf2375490638f9240a48b011c1d75243a016490631882d6812f036404b523f868e1a62421c5870b020ea442151f7a3ee303a91ed19b05b948ee26384dd177148e606081d8a46f06fc1aa52358d2a18242f25233807e027a3aac51106421d528f0c38123c111262248678952f17c454b4ff9863a0b347fc4bf797ee17fc2fe8a9897ef2b043008bf6952f17d42f98a96a46313344cb522f872204343e1863505b21d9431e84b8a45b037404c522b88e210a231ac71d0e3e1d9433c8635097148a61a18698a05b40b425c5129859a44a2913c40d007610524d3c4c7134d489633885530be2488e7ef856ea3a319c42a985f123a148861c081011fc610ba90fc42f08e2116a48ec1071239487600e842ea437170c2e28bd8a43319443298b1aa42f1a7c34c48bf823222fa2eec5dd0b0d48461528262a38b030406191c4a417007400681148937126c06351ef802647ba8ffc6590d4a1a3a8fbc4cd180147be05f842ea3d30e0c21750b786861a7280ad015216d479e33a915b8cae456a8efc4b90f131d943c4475b88fa0ac48e245eb8eb6189431385eb23b3473c27b475b8f7623ec808875aa34f18248d351c584c6007c21751b9898e13745df4c29898e30a28dac3a31f0d46a61789187836603e40ad51738e7a1ab43d6900b243619928a4c5510b6a17dc8b744bd8ba212f2493c927097144f62a98870a23f402c16e5119801a088288bc011017a098a2c9d10f202a41421dbc3b70b25442624c8544a207135c2618bbea1ff0e9422d50f18ca2195458150b58752116a854c4c3186d23ee33888faa14f0a941624e679cca38dc2998e669f3f194c7cf5089838e05ba156c1f7055a098a834c3ff0b621762826c4d709b2130c5e04f9f8ce217c47cf502d8c7a0b627fdc675222d3e7e2a988fa9ecb195408691189d1b17dc6244acf8cea19c45674d8f89b2130c5874d6f8b6a3a326b4c0d3214d34f628a91d899df068c816470583461c1246dc46b19dd16de2db88da9a3f1a0c8b94c9981be01aa649d1ff1de10cc60d3833098c70a6c83447c581a61f12438c5f710e1232e3248f64915712146c746ab809e1aaa271c3e309c506960d291e6912f033c85a489585524522128c29b04a114860d485208f7b0a743de484988be34f241fc517241520f61558fbc904317bc8da481d8b6a44f2147c0dd051d1ec607087b090071a8c7fd47ff836e35a22ccc5991a3d1fd60db854c8f271a7c34b477b855a3e7a3adc63909ed1d560aa85070c960c62388c07100e6443a21fc4830562031a21ecf0d047235ba0b6c26f02da200c3ab875b0dd21ffc03880750a3610fc21e84f5120e20743fa88210ef6146c3ff87930862195c2f6807100de122c29b87c1037e1d543888c632352037464c481d8ffe01c40378173021a23b2401c7ff00e201d428d843f087a13d448387930bda22aa21ec7ff0f261a2433e85ed00e201d4037876f0ee61d5c3749109087a2454242854f037e075441f47118ffe1e4c2f681550a46232c8848914887f10fc40e87ff0f2617b43fa87110ce6241c29190888e231ffc3c986570d1219f42f6807100ea01bc33c87c10dd21d5c0b89105087a06fc4018914887f1ffc3c986570bda01d40378711107a1d543e08757087e0e44476475580e201bc03986730cea241c44b8155192609f463147118ffe1e4c2f68849112a1c440c787590eaa22ae88488218a46245240ec7ff115505b6137816d209a20843ff87930d1219f42f6807500de232c884843d103a2452465c757119541363ff87930bda1fd4455904d2113245488490ff220941363c986890cfa17b4038807500de15142a48485037e10f487f817090431e4c21886890cfa20840aa85070a1212c4214847d0d2920863ff86570bda01c403a89070ce61f0c3b8910111d91d5632b89070ce61f020b6c26f0ffe1e4c2f6816d122a44243aa875b0eae1df43898820a087195c33a87c09197195c2f687c10cea225a410c7ff0cae17b43e086331042232a487c6090c3d232e2f6806f00e609c442448218ffe17b441e8871104105b613787ff0f261a2433e85450a9212140df81d502d920fe0b887f482db09bc2f687f5134205b241ec605123d20ce0ea91b88fff17b43c987ff0cae19f403a80731066440c2f485eb0c1218e434a883d0a3619c43e08fa90eae240c8848523121d20f633e86950a3619c42f686050f823ea43ab883d2212148c41f48418ba23f1417285aa906717b433886e58cae1b923ffc6710cae01bc03988088f27195c2f6806f00e61e4c302860311a21ffc41948099f2e09c23c9c7930cae17b403780731196181c420891f0fff09c43388f968f2717b482187ff0c0e234488185530f261df44388808a08717b4039806f042209cc7bfc70d20161c4c32b82d70c6e19e23ffc5ed1092440c2a987930efa21c43ff4905859a0bba438c20d230d200e242854e8e1719c4482426f90e2)) (q (ReplayFast.packedGroup 6 0xf5c7bd4fdf9fbe238248bc55b00b2015c9a94531902a14c448b53518b4e4ab2884c5132211318e0d18c62a5371a8c94d534b812a4d42995c51326554cc62f89330a61f17c498748338d5220ca8ddc5f12375486634f87f2a41b14449a550d58c0a4dea22ac6572431114e07890d487bf08e4906439988aa1a24229403180620f7c1b6856b096e0e629cec5910df2111a9cdc71920a909a61349208a2af194c8ab539985760ae40635397808a435a3f9c7f30d294e5630a8696a72712ac09f84f2a723043482a538f808a0eb29c6d01d2717403482a40ff8d2e0ac494a831701fe056a9c4c36522870aac8a15387867a0cec06350538d420cec34b82ab20a54a6e18e929aa70b17bc2fc8bfaa70700ec0345381808201140c6537f80ee01f422c40d781ae026a9bec131024a34c27acc32503aa3d629bdc55f042e16029bcc1ab02bd4dde0cb819301e6417a9bac02102a24a7a9b9c4e717bd09b6125826ca6774cec26384dd16d5082e1059050863301e403d8318a6e31a040cb52cf80fa4b3a9b7c1bd06294d2e0a9934aa6db06cc0914897805e225a9b5c1b502bd43ee00d90faa59f0dd40104b1d963a29b2129c5e304a543c632b90f09fc70acc11b45058a2212cc0a98505259e142a282c5110a0a141c21481531fc5053e0a78506a6d34d8432653678596453a9b2c20720a14d8e07e864c963b2b441258b1ca6c30b3c1688020a6bf046440352ad856a08da955d2ad255630528cfc095233d3fee32b8ffaa6bb137459552f789b64bda9adc04502294d6628a91fea6af03d407b864ca6ab02cc06181e0a6a717442d642ef85a20bba9a8c51721d514162888504a68f12249a34cd199a244429a7c1cd018e022c69e534da5ea18829a5c4b30a0d4d26907879ea68f17e48885345a68a137c9a1534596f6134c5b4533789c24cda9a1c4c916d54d062588428a67f138499f533789aa2ff287bd33709be13245e044239faa43dc2118790953b138426a8a9ca67f1354602533da67a13742638a88a67b2a742688a86a37346e45d984d118094cee5b484d116f54ce699c84dd098e2eda99ccbfd09a22eb299bcc0709a62ed299acaa909922ac2913c415244e3f2a418c11910614cce2a2854f0a4a0732998c5530bc90ede30583b6a5c74b8c3dd532f8d4a4cb62ea8668a6571a948d2434786420d1c0a6831497430e441c78ba0a4a712a4929524d8952493294ac345252a0c4a24ac49d092a031a8e7d1cf1f214ca62f291cf09e94a463389290a4db49b42b7532782aa0c52992c4cd09b22a72991c4cd14c54c862e38a48a63f17fc2f88ac4a63b131c6175243a4861ab25cccb9917114c6e9718714a6334a24063519387220e3c5d1506da0da1e026b9c5f10b8e35cc8c953178f161e0c39d879f069e4c56974861ca6271a7c34c93030a5949861069260a623042c224530f8aa6179a8a6d14d24c54c362618bba958317bc56052478ce2491a695cd2b232541ee83d86229eeb3dd41224f8b9f164bd41a7530ba356188a984cfaf18771cf4195879f24ea1e4a4e2c6730ce230ea2e2c5c50b8e2712983c0df032d4c161588792a2db1f042a9916ca6071a7c3c9930189061a6285cc00b21714bfe23d852c893711f48f0842e8927124c24d52fda39e17923c4c4b90f1246ea5fbc41b08752a5e54b8bf6a5f70df41e652258ca648922b8c7890ae14be60c890e303254bde27284cf17552ee626f84c917714bd635a8736a5e7137c57448418ab62102978c5b31cfd4bbe2eb8e7ea5db182428d926ea5d7120c29652e98c124b9e1958792a5cb072493c52e3a02213ca970d2bb25bf01040ca52dda36215fa96dc48b0c3d4b661728312a5af006c00f84b48b070e9c2c15271868649c296ac1bf206d4a3600f928ca5a72c0c6c78b18a5a31e7c30f52cf88f610a2966c155064249f2082c10520554b2e338873ca5932c5457c84c7160948d628d9234a58f081c52452c58406160a961c55b0b054ad619092b4a583146c34c4be7898e2f9a95fc1c906a94af628d84f0a56b49f40a6815125693e967d2913aa57706440ca80d901354ae62548f90a56f002c00f83aca56b449469d9254a567196c2ad864ca56318dc16b510da21a1992605c6730ce2302a85ac5170c06024485a52af8a2e180c00680910752487a956c4db2559457603b807d015602e48ae528d803612d4946523b85a60c4a826d23b209a139c6818c06a4774abc91d92aca55f2ffc60a84d1175d407e073901ea55b2f342628c2aa557301c2658bb4a55310ac953c47b08fa49ba952c5550c16179a951c4cf15c94a8627384d5160d4a7e18a831700f60b4a8c0c0ab016a07848c042d385a60b54010529d80f201dc0ca50138cae404a94dc33706cd4a663398671187d487e90f8458a52f0a9412e529585621a5a802c313200a1932949c6a3066e1a62948c7bb20223e42947c37508514a3632d82d30abe1932945c5ef0bf62ae2939c5ef24e52a662f78a98a51307441b45255866a0b3492a5287840e0b5a942c5ad0b5612047f351b58c0646d2941c5b30c394a060f9821aa4e30b341909270a4ff01fc138527d859a0d0c18a527b859a0d0c18952798e7a482293bc6e302e949d6304861ca4e717ec5625271862a0c4c0a681511a76495254cc5f90bf62a62937c69f0d29172e2e185cb17a12b062fd85f71581) (ReplayFast.packedGroup 6 0x4fe42d98929275216cca06866f017202dc30b8017046e02d40558077002a001c03d88cf12264f4428b81df0436045ca0987d11089244e3018d4c919f005c05b8237017202ac2518d011226233c2458d709a0334846808d609a9b45741d1937e86330b3418c4d218b1a162c7914d018b1e364a120c225048120e603d8079059a3fca120c0b7015616cc162866f125108969fc80b7015601e42d9855b0b5a089441c82c1058a18143378ff92426209c43d889f040609043809050907350342d98d01000e005c10d94131076132441c4d01a81601dc03d860505160a4410186810cd224b444f887b11ef19c42f791948fa301dc03d80791a0223dc2c78d651aa21f4469048f780ee01ec03c8d551a9a34543e8c26711ee1f42486c90d1a21341e6f28e2a9a03341c2c78d00a82701dc03d8d62a823092c7a0540f9b4215ac6d6540d8156001c7e5540b80f601e41a1924ea813240448d84c311e1501e3a483baa80301ec03c9400a80b01ec03c831f062d500618e8316a7f34bc48bfd17f12454fd603e80772322242c20d88d909323f529f8c2c505154fb600c80070761210e3018842a7bb180c2bf53198ce217cc39e45c98b924f7294fc327263148ee18f929f04b248ea94fc02102ae4a7a9d9c29301b60262955c3110c99339632d8ce4a4cf3fdc1b5525f81a6334a924d0730b5507b60f381ed05ad08ae0f382390455482660c820d14652c5e924920893cb279458b820914cd4946933925f15793396140821c996318ec16b4c658cb619642ef41d1a7da1a14343867b0cb204a4099813503a213842738c65194632246528c4f05f20b9c1b48ff701c2326c0358cb30816153a632d3ed03a2138427381350266040c6588c6519664fe406f806b213619640ea940b05f233a4637840b0806338e672839519c532ce32d8c0f1456083457d4c6581be01ac632940099634fb40e884e109ce04d409981030cb2315417c93f928122ffa0e8c135026604a4081865b0cb24fc492893f5255628cc5818c19041a4ecc65981d1196250141b1940118ae314410e80470442007c0f891b3076150067e5908d007632ba659c6850d0e501c0cb4cb18cb22c0c32d8c19146608346328c5506c6314a632d09b211a319465a840b080632cc1ca8cb0a767196417c8c8f19464ecc62a52518206196c32c940928160be425b8ca318aa28cc5818c19211a49429f8d40127e1502e32c940905f233a46708ca318aa074c7df540983aa3d64a03d09b189d50166748ce1194631540e88fbea6334e6498c53e18bfe4f82a01c1d50a91500632c84e1021604244b853f9a7f213844cb810715ed1cfe3a2873e888b11141d853ff889643e258dc65b0cb22c6c08689b8a7fb17dc2a8916ea7f7039414a53f98cb24fe2923c5f1248d4fe65878659180e04344d753f7936e043460a503b8cb640ea9fac65909b6042c58c53f389ce30429f8c6591606041c4d153ef9346042c4b853ed8cb619649f68a3f0b8628e29f6c65b0cb217342e38c30a7d70ac414651d9a652106c7ce863923b14ca62f9841b26510c1e165824b060d44362aa860b0b7644329f4c1b125254a6e19b9303242e1e4c18e86a325354e2618887f520094a6e9c4929aa7cf19d47d753e58412485227ec38109fa10ba9f1c1ff04b94f861088cfea7bf354c1f08f16a7bb083467f45818c0a16020edc0df03b5210634f88410f254f6e2448622a6df182440151438906450a794c1b726dd0ede2de83b69aeb35d479482391e214f66344868b03254f5e00f80170022002c190923aa7ab07bc87a53d38a1a14540ad53d18d121a3414840d7806a035a539ca7314b208344e0506d8952154c1c888e1083641b261ac4ab2309306e61a84c918351b460ce80d50da14c069808616a73b0ac41314ebf88e60f2a71dc6a3270e1a6271cc54501ce15226f1c5c3248d37466e8816702c6378a6e8cdd102d23afa715ce2b1b5d38967128da29c6300340334e299c52059471c4e2b9c7605947154e259c4a05947184c479b5a368c6d7846d03ce0db41e9939c94ab0f4c1b681eb08da4e72528ca51188e294c2da8a54a79f294c4f5821113a94f361038209163529462e685c30b762942940c0392501311e2e385bf188d4f2e2fd9110a79304dc0968d30a043408411b53c7a6ae04429e2c32503254f0e23d91eaa00307fc80053c187f20f129dfc5fb0bee2a329dec0af01861282947c471251d4eee83a9124a6fb4e849be8d18a77301cc0388dcc9c0f11942368e06a76f01942a753b58072088410d86050afd34e6334867d0d0234e416253b381be06b40f053b18d4a153a9d7c55b0ba2160282ec0e120b94db607c936ca75b00dc08a526d81be078223cc47906f60f32861c3d9218518462378610a03b14342918506a01b403480e4cff99fe18b49364cff99fe19929d5c23304354cd623d8426953b2a7499a420f841e41429d4c6a50cd145b6329916ca067095c9384829835601e407390328313062441453a78c0e0afa365c04b0d95200603d807705162002235c46b23e14e9623084bf23e14e8e06f854e8773119c1b883b88887037423884430132003421353a1826204ac70948fd89161a9a40ad3a10e6514c629893a3102a139c47e52c186564b026b7c20d1add4e8e26785308f2b17e43ca53a18e464dea9cfc13f0e694dee1658302a6a7)))) (q (q (ReplayFast.packedGroup 6 0x1f5e0db84fb02b91f466498d4489e713cc0e481c5126913ce50181c3128108966ba84f3044a353a3b3c767132e137c4c1476789a61ac626489808bc327649258a0489e735d411f823b1aad13061ee83d11b150fbe01d806687c7038403543b58be64a42198c6511f5d009601285cd101e131c40942ff821a404a161c5152141092628d917c8483106c2f992fd09e100961208025281109062d9866f0482009405a80ab03c201dc03c8007002a04540c6918300fa0fbc12483b506620b2c1f1889105862262124c3ef016a02ac0f08007002a045403b8079031a460c260824909e60b2c43587d7038e3aec17f8e2089e722342648888898301dc03c818d0cea31dc6308c7b02ca1f6a1f7c8a70992228a1dac07700f2001c00a8115031a460c19882d90e3a1c5c373873307c60ed447184c911e90f8e3f484c90fc90ed603e81c71d76422471e83510bc20bf444c433180ee01e40c6807d10d61f5c43982c3838e3aec2f08e3c849302d405581e100ee01e40038015022a06348c1901310ca21ac261885e848316cc18c86810cd1077e1338e42804b009405c801903be3f9c99783cc83bf09242c48025076a01f403d807903be0d34892918d113e1ff4120884f125a200c8c8917d06721ac41f186090b4e242c28d890111b20fbc09f8c3509563b6c76e8ed326521db4198862d0ece1302120c1df004a46343fe807b224a227c05c807d003201e4401919122fa1824485851b1fce2404496813f0956092c76d84f323b24fd43b788d90c061e3c987892283bf0b0c19588af2816227c12081de8f8f194c8e846b1804a01f403b85130c0e43ac7ea83f907c50b0e0128249125a22bc2c480b9016e02ac03b806d003201ec03c924f113e1a848c88e190d2e242c7f389010a36169c25586b1065e0cb43e883ef0836107442782c311b2092c24c91b51e8e37e478e8923019e171c3e347d1848202dc055807d00f61f4442782c304963d123e8c67100fa01e43e88c951f4a23c23e8c07d00f60bf409f8cc319821ff47d483270a2a3f1c46c46b19202464448584ab0d4201f403c86b107de3b746758ced027e3ea43fe88d90d8f181c7d646b1816e02ac03d884f058650421f7d3f50836181c46c43e39182173c4134249804a02e400c83cc848317bc49641df90f6195c9f3411d8bf63eba025c5b307c60fba012c1df016e02ac08e8241004a012c162919c80971f4412080ab016e0af411f804b00fa01dc036800700f6005c03c821b0d8e3c147868ec71e1637a4781823705d20b94233837107c6032c2c48e911e0e0eec0d0829b0d6100963e8823f048202dc055800700f6005c03c85b30d023f140128249057a086c3638ec71e060b9417e8f06849316cc3408fc5047a02d40558077002a001c03c832702220764124827f0fbe1fbc3eb81c31c6a37840b38ebc8fdf16cc3f78007002a04440e181071c691f7e05a80ab03b2001c00a811100ee01e442b87df020e389471a82e92741092605a80ab03b2001c00a8111047e01dc03c824910ae1f7c0838853a32e388a124c007002a044411f807700f209243eb81c3105f377475c81671c5d09262d9823f04921fbe9d487ef0fd2130c3f24249800e005408881c3020e38ba012c23f016a02ac00a8007004a20e4193887d10a604440ec87db0386041c71a827f1c5d009611f804b016e02ac03e807700da001c03d801700f20af410d86c71d8e3c2c6f48f031e1a0ba4172846706e2032c0128e91249e3c1c44c81a101de20bc14d824920551f4640984c9101d1b1e05b80ab000e005c15e821b044909062d9866e844b08f411f8ef8823b0474112832504820c6444f4241904e24b433881df047e17bc8ca887a844b22bc08e8827125a077c11e804b016e02ac03e807700da01ec00b8079044a493c44f8241057a213c1258f1d1e8a3d0c6fc8f41046e0f8c233837101960cbc19685892079090605b80ab058a0c9c1204225823a209c49681df047a01dc03d80172816227c112832722d24f441458291253a181487a424180ee01ec148860522fd089605b80ab00f60af4427824b1e3a0b9479f411d83be209c11f823d016e02ac003807b002e01e408e889f044a493c41c82bd04363be41728f04844b01e47fc411d8ffa209c49681df047e08f402d80b7002e16cc08e823722fe156c6c482250d8e1f4442785f504da1c3480582408fa3196c00c80070c0a0c8c7f6857f0a2645f41d68fb708291b1e457887b20a21c5438b90110e421ccc36387d126f60cac35091910d32240448588458a3612ac27947d185fa0d3a363c593027e46444854225904e089448d4241a0a221ea112c92d22f217bc30486750b9e23043e091b50d6a4b6c46c413d8cea04ee0e39278823b1ff409d813d023a01dc00a807b00f23b246f68ef702ce428c724413d80fa01dc00a80791dfe37dc76981672146394209dc077002a01e46fa8ed11dfa059c8518e4e823b17840ef822500ee01e42d9811d1bde372c63382fd1be60d649f388ae823b0dc423385e3049e092c126804b016a01b400a80790196009409d8ed71d963b1409e86c701121b04001811d024639e209ec07d00f210c421a8ecf1daa4fb42bb85ad21dd04ee09d813d20550896025807d00ee01b403d80791e5e37c47668f2d1e3e032c012813b027a119c1b8824d049e40aa0efc2250482) (q (ReplayFast.packedGroup 6 0x69436d86df0e921d4c4248dad1af636840f38003005233ec87483d912011b461508db900ce11dc63346cb87fe42ca355c2ab018e0b14241917c8a3f1194151903e89fb019c09141a98a66067c6d784610a3d01266d68daf06da1184028807d079e101c033847b0d5636e43658d9f0092014c0708c7720e641d41548da31b4a36ac2c8819d280e31ba024c07d08f61aac6dc86cb1b3e36bc6d683cf090a019c62f8cfb082206a42c485911b46454c1539073009208dc00d8cb309fa349c6cd41a986da118402883bb02561d3c6d48d9b03524db46d182e71b3a0a846d580710da11b2e2428063081d1aae23d8daf1b5a0f3c2428067055631dc20886ab1282367a355c06708f60aac63b8cfb18be1aac0958d9b00aa418c004801d01fa16549b446ab80560db42308051080e3a9c3498da51b5601cc0ce829b0d961b240958d9b133e418c6d180ed0d551dd62408067055631dc00380250f6236da2a1c40b01d201aa14ec2ab209d09fe0318cfb01d2019c62f8da3053a08e46d48da1228a0d8c141827f0a86078214ecda30b1236a47de9145054a09946d287a514aa178c6d688cf1b61094e14e8252877b0aac30b41f980ce0a5c63b8da6833308ec6d08fc11b4d019e0338db30332118c6da81bb1b3606c40fc41998eea367c0cc8dab03720ef20ccc7751b3e04b46cd81bb033236d23bac8db12521dd2203c0d301aa2542033c8db1b4633dc67d8d211b6e369c3de8cf719f6018c6cf8067077b04b46cd40679b4e33dc67d80671a4236dc46d8da3015e06e47fb8dab1b423f2c14f81e7001a284c11440678df61d3c0338d211b6e33dc67d88db1b460f3c20084071b5e36b42c783bd097612fc68b8db4942716242c78fb51b5d019e67b8cfb015e019c00680090d9a34846db8065281e36b405d80b5277a210c1f58a129a4333dc67d8c5f1b4e102c06180af01820b0486984a51f2a4ef268bc1bb1b3534060958d9a99f307fc13149519b3e018c67d48f58dce1ce41aa48db91ea16643baccf719f5097e1608da683830a8c1f7419999ee33ec0318d9f025a366c6d4895119ee33ec0318d9f025a366c0d98d9d00e206340578fcb0072368401d8199053e079c46d8db7281e08ec3ba825f0382250c96189448eeb33dc67d80af1f96018c6cf812d1b3606cc6ce829f11b636dc00680c30b12163c1e68dae8a3f12ec235851f0e971dd43a548db826e33ec7df8dad00d6100c2058daf1b66035446d4cf7a26e04dc0d68d9e99db09dc1604ceb8b4e1ff21f7c3ef1b551aee4788d9b0b33018c0fcc12d1b3d06a62cc8461054e034c1ee81a919d6008c014802b1b4236b40f7912e8353014462f86b70d761d141dd858922aa08dc6d2801b03f20bb43268dab18de06640d481a31b6a367427f87f527ae057a675c3dd01a61184028892326da3674038899f0b1216741dd8db90e920bb46d582a3034640fa4cfd153133e3682670c0e52129330e175864d06f203f425a4cc186e20eea031c06301be36a48468da706c634e417c4cbd880238c47da4c478c3236ca494cda300c636dc06f89291b72369c7fb806b1f96368401d823b0c32311c2008db29253369c15580df12520b12031ccc11b5e018c65e8db89983100c64c4cbd9b5220f46d34cbb81f64d8a65cc6191b6d1bc63788060996703946cf80e1025633ea649cdb108f236ba63dc2e71b5131de02980e1018d31be039829b207d319e14c8da720ee3692630c0e91b4d30d61558da696b70dec7d8499f847236a44a8c2e91b45246e1bc912c91eb23d46d4425187b2369c1288db521d244e46d680e101aa117c7e5800921861d7c3a493a520c6366a128d0e92272035422f853309221d7c3a4825092030eec2c78db684a312ec1dc41e583ee07bc1458db308c201441328db71236367c06a895106460a4c33e8689032e07941ac8da883cb07dc6d2807303f2079400d8dab06260d9c480829b02b21b241288d9c92a307dc0f7905d0515018e6d390e91b5a11b403191f10e9a1abc7fb8da112a20a9c4a049519b460a842c881e7045d252e205806a92831d84494c3631b51018e25f8d9b035a018a491c0d300c1246e6d4891b0556037c7dd491b8c3236e2480c1a711eb0ba46cd48f185d236a246cc47b09f90fbe1728da886df0dc41b78daf1b5a0ff41f7484780e6211a467c441251d1be637c8db70f7b08ec7fb8da08df30f8c1e790e91b5a100c2058daf1c0e16441b686f90f791eae01286191b66369c15487aa8dab1c949bd4145a3ca1b540a248c1864e022c0cb487d8ce221f2457c4e123ed229e099812d1c29228e0978135026e382a44fcd17025234ba44cce9104ce36fa448cb8512fa043456f488d911a2544085894a911b041c0848a60829f14440a748898956090243ec6730cea2d6a439d1391ce121ae4358e75086e36ca435c439086636c2432c65b21210946822825090bf33e467a85911975213e32c884e90af196417c8c6e909f0be467044458082196c2224117808a045a222c3750889209e32d800b2125204e0e887e98cb2204c3f484c3099a2c0a3f4c8130cb21fa465948138cb619644098cb3098e31041068a4e9027196c32c84c3099a4822407ca2d14a6131c51c47fd89020f323f7c7ef0b1a163c67b47ef997a162c65c47e9898e2c623f2c65905f231523efc04120751f6e4cf810b12d9) (ReplayFast.packedGroup 6 0x1e1c38f86dc8dbf17fc10887830e2e1b76658856e8db708344e546d78cae4c42368c107021625e2364c5250c261a521b2c6a306ce0d948a1869686e311ec1b846c39b0e10d46c246bd9b863ab235dc04524160eba357c8991d3518461be8fe68b5f02c491c45a188c233ba2ccc7db0212041c57f409d81b2027201ec193007a0642115c24b045515b635686330ad9163e1c887888b1700f4916458381b200f404c4543891241ea299cedf1a8a08e47714521807201a228fc48b0c3513f69e990a087070e0c21644718be245b2234c6571f5d117658889e314ca3ddc589444d9ff2449419a80f922aa0bd2223c39111c110863198f9a883f156c2e98582880f19fc22d43ef8386041c9cd43d5864e06421dfc45b08ae0dc61ba842e86df34ec17a4309957e122c54d41db9a06076c27084e717fd0a8627093f2853b01f423d9140814b029470041db9a06076c615427f8932078a0edcd0309b6301a0d5c1ab03b509ae346836684cf06dc97f425f859a44c212ac2551c2a04d46994255825e04a468d42538d520c9447542518c0e128211ec05700c508b6135870f05ad08ae2f792a483f318142c241eb8ce619547d241e98c0e467a0f2d36d249d067e15b9146833339f40b28dc081f70c941b4400188c6033c21a84ef028e1b7c36e87530d86107c0008086814b3d241338f1080cf19fc9b8406383de246a027c23903ce00a449182150dde1af2024c22b00521bc2001c0a5009216240cc8002809306640278daf009236dc0cf8da30b1e000e6d3804f1b5e000c6dc80491b6e00940318d9f00a6019c02e82ab01f636cc0638db1080e11841ed848306e236d41dd85330e921d7c2489139035300ec7e5419f809e36bc0018db9009236dc012805300ce0ad49568199018e11dc0f2825e833303846d3404f800636e43ba8da6800701246db80030b12162c6d78c4701c632f2001c04f1b66000c6d7846d009236dc0328dad07aa0db41dd874d0d5e06646d182a101c601246db822d1cda08ec6d28da71b420a946764199833e45546d391530331067e304804900061aec2d74199809236dc0278db300ca36840018daf08da36b41ea836d07761d1c82280e3004a019c6d28da703d241cc15384711b620b0413282528007000c2398db3009f012465c40039b4e000c0248db7004a07e40318d9f00a6019c070907518ee41cc6d282a91b4601cc0f58dab009e06640ce84011b6608bc20390470a3d000e0248db7004a019c0018da31b4e038483940039b4e000c6da80631b3e067c23780491b6e00940fc805300ce038483a8da5105a211c37d84070e6236cc30885e316b636c2001c0491b6e018c6cf8067000606743d58daa8007369c0248db7004a07e4029806701c241d463b8da5055236ac41686f70e5e1bcc3a880e10006019c39683331b3a0bec0af84ed0a0236c4234836f084101260248da68293100c2cf9127079501261f190e91b5a05246d980631b3e100c6d781a904a236d40248db08293150c6d340fb88fa0aac63b40a988c20f4422640a599f644dc00184fc80bb03a414e40038006366c2cc913719f5000e0528003186a36e2001c309014a03e46ce807101fa03ec0018c5f1b4e0a941538da51b4602a4379805d0b1220b437c8cfb047a36dc0a48fe51b5d05266d1804f08da1b2420380d11b6609fc6cf405d81521bcc0528da7054e368c02780f91b3a0a946d281eb061201c400183ef0d9205246d784470df2017467d4149814a031400e83cc815303e46ce80a51b4e0aa46d582a51b4a0bf41538da303d60c24062800301da007482286d904aa05242f180a88613029406280f91b3a003c00a819b0346367c6d588951b4d02960528c7b1b5502a6276842f1b61029607c8d9d01f60294397832b00360b4c6318da4814b0c241df80f91b3a068c4788da3009e01c407e80fb0006317c05480a508c2117c6d78db10b4211e2052c30901f236740d18071000623c46d1804f077e02a400a800f00ce117406380a51b6a36cc8428da6814b118c05243bf801e005403380c9080e031c23b8db2861303e46ce88f11b46003c00a80671b720c240648407018e36cc239847508e236bc6da8db109de12ec1df874b0a410fbe236846919250c266dc80f91b3a068c19588f11b46013c03880fb000603b400e801b05a636940f582fd061209542f18db107de02a436e814909da1e4434e43ef803a003c00a806708ba119423684291b6636bc24990b2861301c400180ed0e0e411436e86c9029211b423484ed1b5e3fd46d842d384c647cc12e41c18b4a1932052cc611b65000e00180a5038236e214bc11f0dae0ee2052c003052e006c05282631b4a0a6c1f740a5802a0a5c0078003003a002400d8c5f05a6029411b82998b461932052c2970036040405241a5a3e634ec18d40a5868647d49274003852e0074004800f002a019c6d182a1053e0a646dc8dab1b4e36943688db30006225463b8d9f19f60294169830f061235ec6d086930c2e00a411c8db50a66069407e8d00834b162405380a118be19342d0917b1b5e36dc1ee907d1ad236c421891d4814b368c14b82991b4a028e00d82628007368c14c8da5052e006c13182a11b7211f46d884811b5e0dc42418db5001e1b446d982991b4a369c14f8dab014e029405180ed003a002400a82fb05a60c3c1848d9d09de))) (q (q (ReplayFast.packedGroup 6 0x3fdc84d811b05e236dc2be8f5d05221a041918c76931f0b446dc47518d421a5a2b0c98f132a131c4c84467898e136451b42eb83de3624110404d809a014475040d5802a00940328ff701aa068c0948ea2834700e443281ef00a60bac03180fd1bd1035684680651c7e04b470e82e91cc900560328ddd002a3adc03282e91ed5005601c81ef0442158415a81ef255a168c7fb8ddd00722194029839f0afa005403d8cb31b3a330c7524015873e15847fb8df3079e0ff46ee8def1bda3a9401c801503de4ab42c488651f9a0bb417482eb053212d42768f4d1de23d847ab80d5053601dc036807908c2014466087470e921d4481f8467086a380c0d18dd89bdb0e7c2b081ef255a168c7fb8ddd0072219402991b11d4a03f49b44561807207bc2b08dec9be726ec1ba81ef0072158411b80c504420e8c21449bb86ea00e402981ef259e01f4432936113760e8c6db4def9d660ba47b44ded846e02c47e54ddd825a377484681291c8136d61cf8079236204049b4456187fa00e46c48db50b52423c3038561076137766f6812d1bb937b601c81ef00a637b43c680f1015636e26f6d0cd1d4937a695982209bcb03c47d14ddd9fd23fdc7784db9a36208826dacdb51b6f00e48484db59b120ff47c34559a1a603142ac4db38bf2122c97886229b63153c0d885449b5f15543058240833f1a8470c8549033e15126d6d0a3022e16126d5c65d221900fe01f82209b5317f47fd4da78cae04342244d9d80ae008411b84b3256526ee23e92ad23d612cc14c497d8ba6362221fc07b087d233601482391ad11fde83182f48e0308448ca41df83be000a31fc69722861a62307d2b3046d156607484a489af135c55045578e0209122a9c8cd21110cbe04a8607243d082e98f8ac30bea3122082c327135e268c08284c5131904161938105132a0c7c4ba867512e226bc1058661137646d44dc85f71b51082e19389af1346129c4b8831f12ea0b2c33a8657041626e42fb85530c7d082e19389af1346129c4b8831f12ea0b2c33a86570416367431f420b864e04144ca91b5137615544de4105864e26bc4d184a712e20c7c4ba82cb0cea195c3fb87fb064625f46d389bb0cc217e433c87c10c7e1cec38f86b50aae15644a483550b7e082c30e84690c46404c06a860f08ca0cbc0824da7864e268c4d7831f12ea19d44b885f9098a26346d389b91b53367c4a44da7863e0c9c4ba867512e21a2c8d68d649b4b17e43dd4da38a4638626d0c6110b61205609c88149b3719846cd4553864e154c4de4d9f8b8e1bba6cec5ef1379366e2fb8eae9b0b36149798afa9b2719cc33a8acc9b0b13949514d3f9d820f8469f43bf8d1a1a2c1df4d7b8916188a6bac65122e5170632e85c10cc935962e992129ac3156c0fc4815902a0d4268ecd1d025e385a6aac8a3026634360968d0c9a9b01dc14544738d1a1a0423990229a7308dc8aa82a7051534ce2f788ea98b70c9c34686870d16037c62d4d2f8bee1bba637c13f021a31ba695c13f26364152693cffd022d34861e780609a3738e40ec85489297038c4a54d17a0aa070c8064d0381b20762680c10d0dc605ba67dd3ef0212041c5814cf78b8633fa580c2cb041a2c02676c10d22b532f632a865713bd32e62f78be29967192416892dc992713849b94c7b8bee288263bc66905f131be9c5816e98cf19143258cf8898317ec30e419f81ce067a226c2d108990f6e1ed84c098c70c94944426d8bea09b2630c1b1219d141600d850488cf119c80b492387ea248a3edc6a90fb5317e07490ca88d712ec2354c478d4a4422364c6a10d91160e0c18582986b01bc9dc4bb981ba4ffa5add0690bbd03fe1a280fe8bd719cc2f54b0d86424dd2580c5f11a552bfe2fd91628c6b195431a450580121412552c74f21ed2a1e28991a494df136c5dc4a558a5648fa509c50324410f167ee83c508ad267e10e822103e24f42280c6510cae2c52133c50104cd25e6021901a924700a411f892292a325441f083d907a6361a4a8c95107da0f946c649519ee60fcc6c149418a26180c24c83a308a1183e307861c925349c43038faa9237159c2ec43658d460d92480c4172156105228fc5f90a3d0806119820091e303749d845438bf2150a475cb0109922c32470c6a90a2a0c94862825291b7144c85048cfa4fa0b341a191a8913304fc97148619c3e1992424c515201d211e9bb82948fb71454a0147bd8c0e1e5a3d8c5fb0d591eae32d8860833f11dc0cf47a586921a5a3c8c52324dd1e262e8866e82df04340b744258a1e180c21283a108b11dd60428f9704e91d4e32986551761158e2b182628e9f13a426a84e117551d3697b8bb9175e134c5ff474b81ca0782398d23d22391cbe91e881c8e0f083491e88708de73b9474b812b1ab11bc620d91cf0bc90d961b2869889af135c378870709861bcc54485d715591bce33584c30b660afc4e586f314c51c1e37884d70b662a1c2eb85d51546272455285f70aa21cbc304879306561c1c311853514c221c43c587870e76410c1a98a6f066e29ea397c5510bee1874383c79f0f0621c453046f1a64a1bc237dc65120b51be6195869c8def071c83d46f38ace083416d821d19551bc63788aa885b708342fb86550f821ab47f08787201612dc16d88708de3130c55846ef841a1b7226bc4d724ad1b7632b87c10cf2) (ReplayFast.packedGroup 6 0x45402b80530026075405d8532828f0044002821b001e1f3408887d3040e390a04cc5150ff213843f040558026015c02a80991fda191419c82f481770154029937c8133004c08c800f000a17b43028099050a02ec08a8f5881771fe43f885c90fa5026600986a9028e02640ea833901f5026602b8607002602ec056800f000a02641459255222d051e0098323000a004487988688233046412a8013028e001400781610222015402991c902ee390c7068d1306c604ac7174177800a004c0078161022202b402b8053030605dc04c86071fda312c11c8c7e82ef004c00781610176015c02a817702b20b3419a82f482ef0014009800f02c2044400180bd00ae014c0088ff904c605dc145418380260c8c0b080bb015a015c029800f000a1a249e9851301320a54001817786c6389411c890c828f0014009800f023202ec008820321e608843028fed27a6144c7fc8147113613844424147828e21dc270885a828f19d48ca85f911aa1384461411982c2472c08c411f8ce61bea08cc0bd015a0b0402b8053001e0014008821b022203be7258d190472390a02cc43d1e49004e05e821f00261d8440880bd043e1d8402a80531a6202f410f876100ae014c6ab80bd043e02ec00981830ec202b40ec817702c201640298d6d1a8212fc07781a100a601646b688070232047c14b86d3087a1b640a384ed23dd060e40380bd00aa34b415e876103050af609a812f047238320c1c05500a63a3a009c0110026001411087d10306095210fc0130fa2095402a805300220af410f8d55103d0af6900880700ae0154029825ba79214ca10fd0f50307175c17c40138a62480408c805900aa014c0098d31240e35b2009c013025e04dc09a825500aa00444088e131d0643d440b82f8802702f4056805500a60af49e48013028b35140978e828027087c41880ad017a0af405d805900aa014c00881d902c2004c3cd8177030620446b18d311ada350412d84bf05f60512408c807025e015c02a8e910f7308e474a421f900e20c405680bd057a046402a8053000a004410f88bb0412353c0978e90802702ec05681d9106202f415e805500a6001400887b900260c847af825b017f358c09786ae80271ee412a8831015a02f415e80bf00aa014c009800500220be448b93590c06026c214825d0c2e22fc7088d628fa3004400287d1100e015c02980ad017a0af410d82248fa3015c0298807017a02b4162825500aa204417c88170fa248149be4817817602b40f0898f03b12046403805700a602f405682c523f208922ddc5bb1021201e6208119102e206c4f288230baa201a40bc817188339fc4f28822903f015402988a31a5204a46884817a6be310440b85b3103e17dc329805900a619c430592cb0f3e186c242840f070e4ff2620c9e50232310440385d7104531064f2882326be016402984130746105405680bf2752128a4f2c2550cc60be2408c65d13c9202e411880b098e2042509c7830e2e32c443849e58bde182c43049bb864e02544cac6070529263e193860526b125f62fe85511fbd095602a8053001e001408a825486af0d5c6b54927808a4b7a455c6532291214e87680f9036649521edc3db1b324d4c7c0482f97a2453c546473f855e319a1edc8ab07b63642362d2e9069d18d631a82d90c6e18f449346bd82024aea2e5d1bb222a4cc22d2cc590a2e1a2c22d457da4a227920b2c57d10a5058e0b1816702ca38fa0b1c00302c6379a2d0c5cb243631222bec82f02d2058c6e444b38a1a12d2258c4b10b8635e2258cd771af2171c50b4461875e0eb430192128003000429042eb887200bc1e8836d01521cfc1cb41a380de01d46ea419b988230c42618c1883330c7c189408988be10d424886c5011105262fc93e680a30db4028846d2079046e3a8852c81db1a849ca40d58c9a032625984b10041018e32f9058809b370c35e80c91b89000601c8fcb0162452c00081ef009a16742d193b4809b018c0a4804c80c700e47e580b1229607bc03140c988723ad2031c97d0441013601c8fcb0162452c00081ef0b4a4ed200ac60704fd000601c886503de014c2048015004a3f2c058914b131e018c509811b00723f2c058914b08120054012886500a607bc4c783fd00c603b484d908d01aa068c026909105e215dc6c48db513761a4c7428e7d1d523704755819903360002026c409002a009401c8fcb0162452c0d180d50236219402981ef131e0ff47fb806301da032484d908d05ca0bac14c810123ea15f40268dbb1c163a2473b8e8100a211840b38cee809b36fc0268ea11cf6384c74d81690b4115f670b81331d0d046e01c8fcb0162452c0f78995081200e47e580b122960ff400a805303de00944c7811b211a16a42be82f100ca1a4c2a384090cda076a2bec409002a3fdc01c805303de00944c7857d18ee0b940948e5698ef00e47e580b12296009443281ef00a6018c509d357132b156c110457d80a600e40f78409002a00944c78fcb0162452c43280630afa4d5c2ad93d48afb014c01c81ef10ca10241fe8015004a3f2c05880b32296263c19583790afa265403180ed1fee42341e780d5142604048fa4a1390ca0a645098c77024a186472e4c77834e12fc09482971c79284e77681251cb1265669d82d3142633e491d842e8afb00e41958409002a009402981ef131e)) (q (ReplayFast.packedGroup 6 0x23868e184f691ab092c98748c3a6021a5a3c0c7810eee4c3a0cfc19f0d2922fe09f8f90917b122c8ba48bb8166030c0ec405580aa342c21984391a1122ce9b5815f0a4e386205dc0bb032922c60af93c491530c841668343068e4c9c989489b892a0e4a44ac6090d2d03b61a480ec910b067c9374843a46e448a181c32706050af6323864b1b4102f655282bd017a0cdca0082f7108521de0a39012889b21dc7fc917d089a149c0ad4881866e1a8c94992eb0d2d21de2919292872714541c9443f8cbe1bea002c005087d035600280d481930014064419f800a067a434c00512f118fe002863e90b700146594843800a4a6a418c00511c10d960028364853b001414e482f800a40d202ec00500b91aae00286aa9053001494f4823800a4da227cc00509f1207e00293ba9037001471d4817800a4e62408c005270d202e0028828900f00148a147f9800a2c323f8c005259d125600284948fc300149b047d3800a4d3a249c00509251f4600288428f9b00148d8479b800a46da3c8c00522651d5600288948ea7001487e41cd800a0732380c00521051be60028fd8818f001406346dd800a3e3a010c00500411a9e09c85528b8b17fc2e2443ba5e21a9a15ec43b057a4d0a353c6a725da45d236cc1390da70c7c93e45a1838e0d5215ec2bd0ea616842fb81470e7a1e7c73f85b3262a051c7d746c382121d9a2e5c1c306a90b6e96a854a857b1d4c16d82bc8b8b08446d342db85b617dc0a384c715da367c50b42db828e0b6a1c9c0050d424cca16dcbc10b860b6c57243898a4640749a08508817b02f421d41778386041c47240bd82ee19ac1c98753028e172c1c485f70cf21c7c05e85c50986260c9c88ae48b8b2ba49c889868713172c1c440bd82ee1a7c32c80bd0d8e172c1c993bf0712171432c86c714f2051c3808ad28b8b172c0bb8753072602f434f86590d8e4efc1c481470d86171c4ed87010b891b0e0a38c3b27cd18f62e38d2e817b02f43a64389a61a2f2205ec389030602f229ad0e50a110e261c485f702ee02f43a981470a6a148c39e879f0c7a02f429a852314dd14d61c485f702ee02f43a98147052e1cf43cf85350c7b2e746d98bae8a6b0e242fb8753017a05dc14b814724de182439e8733242e0cac73f85b322ea18f4245853506a22d9a31ed193248e2f2a1c4c177017a1d4c0a38ba50bf21cf43cf8297071118a63038fee8c1b001404a9123107e4d2c41481948b9702f414bc50d052d0abe131939d055e1a5a2d0c4c9177502f605e866b02ed02f605e843b97622b8c2fb81471b3e283205ec17725e205dc05e8753072610ec2d093bf0b96051c53c8ad304221b722e5d3bf028e4c222d0d3bf028e2bac8b882cb0c121e4c195882e8877196434f81470d8e10ec5e18ae7130a17dc676443b8cb21a7c363843b0ea616842fb84a9028e1f0444c86b50a3649d493745a18bee1964363814712be367c49b443b96de2bac4c481c318dd0e4e0a38b310bee2b1c6cf89ec856f0cac08e425580823d7a0bbc17717622ed42fb8ae30b9228320bbc4b10ea605dc15e82550bee2f640a39247056e2bb425b90128607181c04a829284ab1d4c15e814704aa0b6e2fb87c10f0e35d437d84b70c510ade1658aec828718243e341418836172a05ec0bd174e2e9450585c7244a083457040bd8ea602f40a08bad17422f1492385c71421050605e81410ea60b6c15b841b028e36943e390110c12050c93742b7a5e20ada16dc0bd028e2ecc50a85c705b623aa05ecd9702820c0c3a98bb117a22f0c20d84a9028e36943e083b51f521c843bb86b5027e146c4108989179e02f41c4cdb317910c0e59a8b3116522cb415b85c713d90ade1c8841b20da4bb42e541418da6365c3a98147056e2eb459488b3176622c45d881411769050e28d9269175505062e1841b1b4a378c7cf87c720221c841c48393049e0934304860d087605041da84f50c7a146c37c8302828305040a1902a8877123488842b78ea61b640bb82b70722365c21d8bc71bc62f1221dc7530db205dc15b83911b2e051c6d287c10d5a1ddc3c387570f5e1b0c2d0841b2662186421d46c3872246ec2238bd90c5a463c50a42b79b2e2f445e98bc30952051c6d283b51f521c843bb813f0a36262436180bd800a22f4350912b0d92386405e82b723a6092c0e693bd0942037469e8a8c82ef05dc59b46d99b2e0af41c886d917aa378c5eb46d9828e22aa369cba9173a131c5cf46c389b22f22298c0dd09410af65dd84c717a509562638ae4828f19c45d982bd04aa051c90b852322062f2a21ec50f0f790ede1908ef286031e7c26042bd8ce246e45ec4297800a148c8c8819f050b148c89542558ce619c45e2421f86aa4bd426041a1976e13245d641478686051a0c1c52322f905de59584c71651051e33a81471652136c59741478cea05dc0a38b3682ef19d45948675098e2caa0a3c0050ce619d4596850d0a4622040cf8790823300143aa88a904b2032205ec6990d2a0cac30483010c76179a05dd379032d02b63398fa68133039485340579976048a02ac6c31a09004e689812f1c190016002866b0025014e2aa83b6800b001440540118b864f82007c5f32311001629881190132015400791cb00ae014c0088005043602f405682c1002607540998532801f0044002821b017a02b4160800f028e) (ReplayFast.packedGroup 6 0xaac98042ada56e0eb41bb837322520ab49ce85b084030b3c10042f3859a0cd48928ff91a76214c17a42ef85de418c17948b183aa145465888b086cb0ce41b243a7874e0e7c3fc4e25880a151262ccc591419388e0868d749c4317e46bd4e1f8ba64b0a70bc0e10529170680c85c09c2b1a8c19b83691fd64fa43a94e138a4e031a708c68d0529245e48b91f28a13455496c4503a52e0d64189442980ae4db483180c308521422025c04b0173104405e40b5a1a6140c0f440a5816a01ec05580b70172471c7e580a49c1726944d68fa91321381e249845a9c0701ec052c02500ee0292700c4e9082e02f26fcd09b12960e626fac60908e137ce03d8077015602dc9f840a5814a08944004deb802e00642b2434b81820d2c4614a15869628526b6d09b1fee0a4201dc03b1f9a4eda13cc279106110ce21c84331bd51efe3df8d6c9bdf271c28f89ce9bdb17ec43047818f0248526f4cb611696130c5ab49f593de13644fa4c438b7e310a6f3c5c714ad378e51985c718312fce2fc8bf29ba307fc157433b8d460cec9ca4c7b97ea136c5f24b638bf231ea4ccc9f90b8e2d8a4cbcdd1132e12ac4cc4ddd8ca245c26eac5fb0bee274233bc555027e19da6e8c4a9094e26924bec39112f930a66148c129aaf30dc62284c318392a7654e8ae9167a355c99f4dc988ce293c51f84c31465371e339867514e137164db89a3098626ba197c517065d2af62fb8abc9b8717ec8b84dc18bde3a326ddc5ef0c161bc26dcd1e108b136de90c86169b6b106c2f54db385e2418c34c4daba1b61e4a6d0caa917ca02144d14d9f9ba238a4001458b8b06162c2a74d9d8cea19c45b24d919f42088c34b4d8d82ba06d40db8698829f14ac0a748b586f222d24a9c1c912a5362e3168d5c9a1334242284abd8bf62af24a9c1c312a520262fd85f71501111e1c891df088d01560428808809b21ac02a81270099358e35781271ac53606202854e88e711cc1e54d7f9b023db41f08d7e9b030fb41e98d809b1336247b783d91ed936261e983e51ee102ee05d809b015e057a1c2c64b0709361e9d9828c979b3e0c5e64d838bf217dc5fc4d798d4a3f0a6aec65324452f6e339867516b92d66339867516b121ce2708bda87e335c41ec8d6c87d735741fb83eb07e2361a435c86b10e639ba6aecd5d07da0f946cc4d5d9b160fcc7bd4d5b9ec6287e2478489143d2f365d4848b1799355e1258cba9aab04bc74b4d4f9aba0f4c6ad4d45808a4f1a6a0c3ab12a10f6e1ed8d5f07b235721edc3e107e63cea025c04b07b52fa623a8548870b19241c24535a17a44fc93745238dfa0912286c5110f5511f66d88d0287132fa42638be082b32cb42868d3d0a460a1429a847d08520e2400e81589a7b0d0c6d14aa792b204345534d2f8cca1eb43d787830ad934b603d807722d5344e006842e81ab156c06a4d0ba73a0c2c34b4b41965213445a049418c0646d41d18941093209fc23c9041081d0b4e05882d29a1311e42074d058bde1cf2677d271168929fe0e28a7e813326ec04c830299db0a4c9088294998701ac8ed91bd260d1fc641f87f103d1296e92585e10412296a660c08b018d25a60e1896892bf195c98c43418682257a08ccdc7023110863158420997717bc6d547d18e7e1f42424c6a9109131861bb8fd697af039c6304505803a1412596c6a116591cfe2ae8bd6834701c40d1430b86161cfa638c30f2711226633a88988de319c48b2456d8ca615b22c7c5fd0b1d03fe06080fe8cef17cc37844718ce211c2210c6770841012611c804895d32ba460d46618cea4652029c66100a525a60e48968934f269c26c9230967b138426a8b4094eb153c0ed49738cea19c453a8c7112e6021459e4cb9a11a499a659c337118532c60ea85151eb203cc9e246bd8d1219349ab86bc97b713545ed45ab8c2a16aa63fc1bb03721a6263bc4d924b531be20a841707860ec2575c6750ce227da45fc4a92309138e25488be87cf3ac4575404b8096138c6c183e71b19319e0898002952317bc2fd8a9098b313445134a758cea19c453a4c419176151a600c3270f552f9e3fe90bf0d292f5e1d093dc978717345e14bd58fee45f25e9c81703ae0c8c1b44bd18cbe2bda5e7c5f919712f2e4618697056a0bd25e4c5150d52400a5e2c6051fd92f0e27084d5144d2ede07b935a97671a2433e854e9763007c00e800d204a18145b74bad81ca0b025d5c2a721c129be05880c50945119e2338a6e974b198c8264ba18cc6076a49bc0f101e624da5cfc4d917cd2dbe01285b30f9a13e42bf43fd87fa00048fd49a7934e266a59ac47907312cc693d8d3b13c92cbe8049356965b0d2c2938698961b13542708c0095d746bc06b841695d3138426a8c0295cf002404d4ac7807a026c9e24a8da4c2278a1b7cff9224a461c1b743b5827e0ed2537ca27099a28aa50ac349018d28468ee8410867f0cfc1a080c69417138426a8af693db4db44654775a2fa120c40146018c021dd24f2c6a1059a0d0c91482f50a4e4db4091831b003647d20cfc6a1033d276e166832124fa0d0c4c4d36d05e920a62418828930f185430980c68c1b145c30649858a26153a4c1c32712f3025428b819290631aa40ea80fa8fb707548c688310fb5257e16681bb036e24de0d282f4922f461c17a490d8bfe4b92472c337063a45f440193892249))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c1928337068e4a5494988290d2d10fe079935a88530f9c434440da4164d6c90f43e7803e44621c4cac715ce057a111c10d128d056e329908a82b3056405d815b0711056605d815b115e088c5e185f9087e0562111c15b017619d411189c482b32f0c2fc815b0176194461786710f761bec3bb862d02b1088e0ad80bb1a7a0f9a100c3910971056e0ad8bc30cc608042b082230b9210a40868a18844717c45f184c717d9080657784c715e1056e2958bc30bfa4f842e4851f0a160e1c1c882011392119c16683430332095c8f9940b17862cb43508d3d0dba056c34b8c0b122e007467582230b3a1032295c5fd178619441c6850b072215a4475867126321bec3dd879f0eee05646bd8afa8a3f147c5e185fd19fe1724328850b072215a420f86fb0f761ddc518846702b318bc32886a102b24cdc20d92351f51147e5e185fd0a160e44564867517a21bea285c6511a5e18b4315916e8a0b351c87c840e885335d4315863719e508062b3820083fb07f46854421864e18321fec67325c50eb60558bd286f710241fe42a185aa24da08fc8e51ff102e633a88aa814b0b3c42d4063814a2f0c03180b90576200c1558663103e0c948be811f03b605e63ba918d165a1f4a08fc5110a56468435540b990060aac8be8663058241ac93880db01720ce46d181da817322c47f840a58d460ce405d8bc300c61dd44018663106203ec63184a30396029419d80c7000e00647e683b11c020eb482640a581762f0c031832506721a8c631917d100603ec0e580050eea20c433185d9014a031c15a811f051a0a2c344808f02f2426c1128fd110060ce43518c630eea03ec0e580c7056a20c4251850517aa192c3f08d5b0a160dec1ba80b8823f0ce440188310c122f0c15040a5800e0292031c0bb00c610a45b184210a3e047c439451f8eea45f4401833906461a8c41c9125059a3fe41a082570fea205c70a9301052a1a0c27ec2990629108605d842916c645f428d88030eea0ce403186a3165a368c210887d0df61944317865f266e24f444c89f0885310a42fb85c90852018c27e86bd0bee2b3c43944fd885245f428d88030eea0ce403186a301762cb46d184211b2e17243288d930df618bc32f9337159622644b244299006182403180bb09fa1af43a784290cca1bec3d986750d6a2d7c28f8b3a8e9f139c5f946bd8eea45f4401833906461a8c41c9125059a3fe41a0881704ae00143fa8e1506d24c0406f82950d0645ec14c822489fb45f428d877510060ce43518b2d1b4610846cb8b590ca21bec317865f266e2d4444c89a8884320e48928bd30009047e33a89f480c702ec21088030c12018c54b811f09fa17249f08def13821ad482144fd952e19441c6857d0d7a275c27e89dc8d7b2a5c1c686510d7a082431588bd14bd047e05d842100c62a5c8be8803063a44947fc824718e2047c3a784e70af91d3e08986090f02268463e411f8f5a1d3c27089de80c70ce421080bb1b462a5c1b78063023e4f844e58dc7087d047e21083391b460dbc03180bb152e1722031c0bb152e364c1c6806313c2197c08f40638412018c531436f8672368c1b747ada646299a3a7c20907191af637d838d0cea0824539411f823e278a210c0bb084222ba27ec675117910a63158ddc884302ec40181590c12271454b8ddc86df0ce4166836e87cf2d1c2638b5084f30cd413c9124875b166c207438d8842362c37d42ad8c621e7c38b928684030e3405e40bb87ce156c10081f9017637cc3028d651786196c32884fd055a1a341938ba502b221f421486bd2672067c37d851b0c5e197c44c8e0a855b4adc6768041055a0eb46c3828d06e6022c162907f046a16c235ecb41098e4d72286c3270a1913f61f3855b040207e43028d651ffa02ec32d8663059a0c7c86b804105260a5412b82c5015e49f427e904c84030f9c10085d30176198c5e184e3857e0be47aa44d9a51a0972268c32124f5080654c80bb1786198c328904d23724cec99e86710d4208021f3c3e7174111367f8800487cf0f9c28a86a118022cb432d8663089a2a7218ac2cd13120c52044c0cf011113365f4854e889b0b341a18697179627b402b44298bf217bc5f684d1174d0f9e5e183e7179e088c3388c0b180a05642668c12883f19d43388b4887cf0f9c5e1841f063e0d0c93d824704ae230c35084d9098e30a465d8c26883f131c20f82230cea19c45aa441f898e113420f815908521c5438f90110f6a199432e9337186626ac2718bea885310a42f98af127222642214c8eb272226b220fcb390be62d521f3cbc31532088c31586370ce2199447587ad19e61c5c5539287147a131c51842238df6197c32e8b0b1356388c6014201823a469c8b840bb8e9e0f9c19288530ab6387c2e9841f1aca160434492710176088c10091a1073e196c3f086bd0f9902ee344839f0ab60c9432d91a110461f845db86bd25c202ec3e6842904660bd24b9c6a31185214e19c885290c31b7453a485390a60f9c4188ba085432a64150865d10c10f9e1f38ba0889b17e45cf43e78e9e2f0c226855b0ba635942c083e70bda0bcc4b98873900618246ee444d8cc6200c8be8159089a182428d933f266e2ba44398b3d0aaa0904994813f132d207e3ba8ff9029a207a573cae711612b1e0ea8515064a2b1a6d6d3571b59214e35183391006) (q (ReplayFast.packedGroup 6 0xbc84d802f084a3b940d5c1ab205239320d5c1351ab100be0178f2b084a3b941d081a9019f033c6ac4167a2ce10a2017c3a1005e0f3c1f4806b1ab100be0178d59084a3b94067c1351c9a114c6aa402f9be213e40038039006e3bec72683951e6a15ac7908439005e10947728463019e1d0c25b839a819f10e406784251dca1b043af8897092205840b3852f03563b321cac3a100d6100c1ca8f2c88c711942318f37100e3cca212c3a1026e35642128e97024a3f6c72644f987423f2a212c42502663932217c3a100d5109609b8d590f1a0e861d08f2101ca3b9421281311c99109602d80af0f921bca1d0cd5901c23c82188cc870d1d0b4e32c869f12510a763fb921684db09b48cc870c83d30a7438081e883f3432c6d541e1915643542eb92b682a706c40f0414f8d8626040838ae2823724ec08389de81931e44002811a816b15546dd409987e635a203cc09922460c9c4bc80f300f22b0c04a80b5060646cc10c8217134e1fc437f842521a649740af40b58132448c193897901e601e404a865b016a269c1d084252696478418891c5226102d604c9123064e25e40798079158626ec05a92af09f207e41d0802104b2032205ac9bb054a0c9c04c89791586196c0aa80b519f1032637f815e8133181404c865b064e0b0a04ccac3012a145c193865b12264d54487881f15ba10bc56590b5013243543e880c902a648340a781950d221d2c0f080f505a646ca04cc83f158615ec04c4acb9586145c4898bd7241a2b2a56ecac30c0a007400683a1203e078406081150841243e0f480e7121d2b2e4d380989587145c32d8628921f07a49a583a3094909a60e1826924ed2306195890f0d2d19f633f867d064e022c9fd88c0902b205408190550e2e42c240ac517012a0c9c8918195037e205231ac6550c69124e303849301221fc2553c6570d592a261038f8491771a942a285130a2a151c73f92172062486451e835b20962a242e888bb0c2d2a266a080bc941f289457a820715351eb632987ac916f358c0ef48238d5629b23d9c21d196a18b69e7862d279a499453647af8d52076a39fc0e914e9169e2d384148d9f1764480462d94a64f3456146138ca2490c82c45e7a22621ba284c3250cb61a8c40f44618cf2490437d4331a02a41520d2cae5141e2efc2f781a5177a182c32b81470b7e45c2180c2cd0a120c520d2c147034a2eec572863d141d0ab636f8300834b06942f78bbe834b0cc43048ae5034a16cc50785d1178208f454482ad0f3e1e8436787af231e18b45df85e7048e11845958581863e49ea230c2ad0f3e2b941d4c65722c10ab619886092506069211ec5fb1bda0ab430e41a595ca156c32d83310c2608f41d48461059a0d0c30892b30b5a34ec0d2927b09a21a043fa922888c32a245df8b2b0e1e283a1d4cbbf0bde156c30285810afe080c10c8add154d08f65df85ef15ca156c32d88b70e7e4f743d983a9250a208c230823d1596040410186d3154d2b7632d82cd21ad0b1e08e82c71f312b2e2ad873f27ba0ea494293ab08c12a9e3308b2a953b08347c2870d20161df4943863b10e10cc6198880316d50cc65df85ef028e02f44208bc1209a1d4419583308e1f081c136870f26c92a369ef83f307b23542540c6c9165a03b40634a73a7863ecc2a249a78432085c010491b934e37121e8c2b520420b8414c439788720f441cb47498aea3d9a1cbc6c10e861d241b680a9072e162448d44078cfa101a2f0ca73032d14ae29585e115ba081c5404a73832603cc9d64a6788124e0a1bdc37b1f0d115e2e8858080fb01dc03e84568bc7178c30f409d993a02746344a658b9e4f6a52fc2030cc1296e2fd8f991b86080c8c549ad8cb626b2224c657089128f62cd913e861b0c3489841f3a5ae07ca0d8c1af0362485a1efc13507be04bc70748a3914628f409481331a5128f64518d0d1a2127b64f68ea11d4636fc1ca8e9e93db04b44f649f586fa2f9a3dcc4c9099e28aa25fc7bf097e3a443dc8d3093e3103c2a2847f25f527b67778de11dd60e54776428385060afa4eece090f7e0f4c6b5476783861d9a4ebc0c520dd0f2e85e83cb1d7e31024e2cd1d026a04a469a47618e9603043b04427a3c2109a414c6531051270684d8e1700d5038e07193a2935b180c7c942a985521e4a4d4c3d91ae126865eb8541033d264685e913f0d2926261ca800292fb195c9b347db8fb6076a423c327108d25966db926e82c7058c76181631bae38b249bcfe3255a1e4a472cd9f07a6341a45ed1551fc60c4a3e8d0d5004208643e848ab8c0a157c10b85848a0b120428248698cb221a221fc43f107d21a634f86c68483155412046f18aaa1bc242dccd519a1214e32a865715c520e62fd888c9053195c4f3481f8a2e427a3dac23725ae40823d9c3a107521f823d6c6550cae2bf23c0ca510bb23c423a7c5c712911af64de810d18391aae554810d12b50d9619183648c9723ac106864a8ccb2a34930820914c9192e475821113a5077e0ef8e528c5f006c1678db28c1b015c80481228bfb19f4345836a8b93194c4be45698bfe08446ae44dd859a0c7c94a834311850f167ee83c508b109ae33f826a898f316426384dd141d14ae2b38a5a852301ec03b82908a3f01ec6a6443f812a0c9c28b9123087e064a048c517012243fa285cc77185112e690e815e88cf) (ReplayFast.packedGroup 6 0x2dc8d088c306b6076203ec51300fa1f820c3c47906e2103a080c70d1a263f2a06cc9012136037c0d48b35244d012e24c810100964cac62380d90d160a5c0c3842281b3012c818810126560d8428984990d16311c0ff829703b20364211404b8a26126435081010d0e27d43458a510bb207ec025838704fe39a417c83610a9d09fe67d8599239a0e542db404b893209fc84d804a83f71a1c3458327179202a2080c10103f507fe3508db083f7144c24c86a1130a151429281fb0d061b3c84d80df0352078a0fdc4990a261a842a28525130a27d42ec890101be489a080c51309321a8414b86592752311c1bb89f51b62149430681010c9a37ac8f4870d081e0de422786b303f607fc33585190e86226a080c3770c0e196428984990d4236c43068c47275227d414b864725ae236449b870d081e113c45a8101032a498c157866b0a331c34303821d274e22dc44680ef1396132428c44eb9296039c45143b9928624cc05c894480b31efc25f84eb0ed21d141dc805888bf04bc70d8e1d1c1a383c22f88cc8fef04d474747f1817e01344e343df87be3a3a3e8c59b217649ba3d8ca07128e071c52642ab9e1e3c9c11d8f6285530aac15447ab836249b23d1c95314fe25323c6c10b0c691ace32c85d70aca19321abce0906ad091602f81c9048a1acc1aa45698aa215a23afc6a522351d3e3388d048e9716d47bb91ab09811d1e10386608237046c084810b12611d0e1a48bca8e831454600471d8ce645d215ec64305790dee1bd8d648e1b299c6fc43ad8d520eb2281cbb107cd115e14b88b2861b156c22b4183836a0c320bcc18302f10d7e1af85028dab4dfc70346518be62fda2ffc5fb04e1066e457819a875b02bc1d64555821a12a409f8d2b25821b522a6c6070c0602a227aca0d09bb13240d244618ca21182263c4c7142d12be2fd85f9152601e45d444ad86420c4a237c6570d5a18d48058387258a0b721cfc6570f62081c88f400f8aaa003a1b2c2f706c9093e34f84dc849b0e7c7c341f5899202920b9c343059a40142a6927c810717dc5f94081883617cc09f938d0daa41540ce871b0e2a1c743c790110e421b9c7c884f5221e05cc31c84ad095e0934127808301021794237902a82d31c342ff821104ea195c0fa82dd02d249e2386c2110bfe3dfa383c65b11711bf63fa92aa8de70cd423246db8bf6216a368c9d72191155e2ab90508d87042c05246c1814a13245a746918e0e18cc31e45d1841a091450986fc8a47083436f85228abb0434052453d94da042c5544519916e2722285c6d112b913e661e820d149103f692c8343059a14f407e829c89c717449d444d58ba219a225ec67922221cec2428355037e4ec225bc5130f790a16596926f0f260a14292834906861f4a0ebc6a124520d0c166940b1796149434b930126da02c415881d68437005c003919d04351246086863488d7303426f8bc688cb0b3448b42d58d1a0c4c18b82d527a50cfe2ae858483af0cfc92741cf83ae073c19d86c9018d118e67d8c66885f196c5e244018ba239fa1d0c0a509922c1a1cac5f70bde4c7460b43778a2647fa0bbc50b1aad029657d83951542195c2048b7f014a2d1433a837702ee3ebc4cd85f9102a2f7a1bbc3a106ee30421d0c3a1014a2d141ca8aa1085e303c30293af040623dc6094377874202945a2840916fe1a7c19586970c1219641ca8aa1145616fc1f7899b0d8e2f7c2fc82778f46410a052c343014a30441ca8aa1063e0b3432b8401062502961ca8aa1063e0b34204842f181e18141d088e3256612f49d78377040602944d3827702023fca217c409074228ac5bf84298b8e10ba06ac521138102965bf83a1085228ac05280d50ba2303c57d842f8bee18f498b863310e1035651583a119b2337457d863d181e21043048c130bde45c2052c3a10d3e28ac32c83951542238c2d985c70b9e303c5d78605042e086405287ab236a2bec06a8519179e22a43308b44885310a434f83a088530e84204842903de24da214cafb07422dfc32c8395154210945a2866107de17e44cd86c717bd10961a183148813238c1d082f7072a0d9455044019826091c05a43a1982619c460a8bc3074217bc60943a18df6197c5ff4395982619c41d08c150bf62f0c1ca887316fd0e861ca866b16fd0e56609839504ca33bc4cd85f50ce2070c1aa87330e7a195c57d439594561c3c57d438d87f6409a054c40101520e841ca85f70719100620080a9072a0e841f493e10db5100626a839487d327841048a6281530afc1f485d90bbe1624200821d05f23ba40548d67025e04d474e84531ca902a61e784091296100c0544401857e0be40998137025a39546b38de51d3902a67828f4f1ea63d4401982eb01520db46ff8747215a035a1f4c4e307432f0c1ca439b8e9e26e21cac2bf043a18b417c8f04835b293c6228abf16c21c3c58c41ab86720da2067c6a31ffd019605882ab249100c695092d2805f109477280cf005e3cc42128ee5035614fc79980651e5610bc20584011e6a3cb423587470e823fa48468e4d00623bea0d5c4251dca06ac7f48e4c835700bc79880651e56109477283a102523a5c0d68fcf072a19fc28b81ab1e5e29bc41741ab835637c421b8c931f8631ea1cac103084a3b940948e971f9e0e840d6920303564db40ca41ab884a3b9484d81aa805f))) (q (q (ReplayFast.packedGroup 6 0x41405240a38146441437087210e22217426188628147006c0fb807100de028c3ee41058bce1c4207cc88b0986221a051c8550e221c9c373808b90de2282036c92b00da07dc456801b0ff619c42f7808b0f861b9c88282971231022e32b887880db2424477801b0ff601c4037827300e201d4370901104a5006e00d807500e201b438490110116094c484406d803601b4367884c80db01b414b801b1212028c3b7878f1256006c0b0810500da2494490865b0c0a0b0a051c01b00e201d4129406d803624ac00d88791232022c48486730cae01b442680a30ee21f0c2f885f3124201e446b40a380e21cd447f408b8036022c966889c811707dc00d88ad10f2195c036884d0cea1c4435987230e42040c39988431b4a235a036c01b00e201cc43c806d113a164c103882480db0994938401b83ee03e4036801b24e101b6036801b011601c403982bf1db1022e34f8d9080db1a7c00d8d9100da022c0b68267254e1a7c32c806f00e6485c0da8dfb05ce36f425c8ef302f604b46ef406d80361a7c038807500e601b46c88eda80db006c036808b8d3e19640bf818102f901b634f807500de01cc6c88dfc803701d4037807300da022c0a6801b030637f40d192172432028c9b54183a54e006c045806d0cb2062c61a8869242e060c213418b80360534045875b24dd006e0a6808b00da01c40378073003606dc0de81a31b9a1d6c3c9401b8116053403692ff0035046616f8792803719640d1815f22621ffc00d864d0a5a01bc03a80731bfa0314241847f0ac60464182414d85a6022c0a68383085a0e0492c414d80da01bc045807500e637f40d1830f029a4c4a08cce05046e37da045c3270cb21a7c31f406d864e196434f863f00da0254045807100e6062c08c88c9111e36a4433411980e201d433981192201062e0388073118a221c6d4885c8233194c3b881190dd2216208cc7730e521dc432987110dd2220a045c06d00e201d40458893120621b438887270ee24404473408b80da062c04a81e10d3e01c403a807325520abc76d406d8d3e062c04a865900da01c403a807301164aa476d8c95192e09ec08c830d060a02d446889150cbe244208cc06d0cb2062c34f808b012a01c403a80731b2e09bc48185eb123d022e045808f064e29541db811904fa14a418b8345018d09be04a865300e201d40398d972552325c3dd8f9f202223b4880890683171a7c0c083270cb205f60b6868e81f305f407c4189852e4aa20bec32706bd03e60b6846704de4cbc28a86a526b211e40c48549031605f40db80f91146102c73f40f981f2048a0c5c5150d4a1524190932f054a062c06b91070012418c45142a5860a01c403780731b9a068c3bd8ea71b96376c2c8858d1ba60ffc6ec4189892e01b49ac86a50cb201c40378073031205ec0e68dcd054a373a23cd35906420c1428a86a50cb201c40378073276215146d881d3031205ec6e681a3000a1dec6ed8dcb0b2211e46e9446782da1a941378a8703a6145424c8db1188e1964038806f00e64d640c4817b1faa373423d80050f221e4a137c46704de20ac9ac832110a2197442e446788ce0d7a367c06f00e617fa233c32108ce042c35984df10fd119e19084668cbb19d432a850d80de01cc2ff85fb1f2d119e0388073106e221c2c98207101907de33581f686bf05b49ac41f783ee1fec49588ef10f217bc338807100de3d92183d1010ed621ba139c86f10f107de495887903ee09cc49089250f321ca4388835e84e709cc32e86a900e201d4039850d041217ac484427383ee2134495882510f217d40378073040e0c1c3848272860f01c4390830706bf0cdc44e41f790f219740388075052e24240fb889d0e221c9c3b88253a20223ba0fbc65d04a620c4192806d09a20b3421281f708ce0d7a359c7250e211abe038807522023e2446e465f8eb2457a32ec65d0cd623fc26188ee8cbb19ac48c463f82da3bca2dccb0309922c3a2dbc21d1c8d0f6e54683db047226a43df41119ba20d0c34b4021804246040884571874225a40e2895c82e705cc34b4385870a1f822a5c67920261c7c16582dd13f2081c53b42099b824e1403c9272839747344468209023503ee0e580fa8a3332143474397872e439a01fc1ef007d117e20188f287d30fa485d444f83be04a4357444d8cb227d21f4d32d217d0ebe089909b1fd217821ccc3ab075e01044ca4395841a16e43984377826603ba06cc0d907d22c2206cc20d01b10356661868901a90dc614a8039133d0d867b3905e86b74d24260427f9a9e0fb41f08f388403195c91741fb872215c410041878eaa18fa080ce1b1a46350a06cc2071559025e18f927d068649ec91481b7089a1a5a03ec07d17864cdc99f8673012e2c342f88a0b0df61bbc32f84e1144d025e99f86630bde01f499b8673154a2f0c50586fb08c219741018ae9236a02ea03ec663052e076a025c51309321a84025807d0d32311c2a590c705be29442ec8f5480fb012c24c86a10a4a261406c85d9206201f405882df118501f602584990a261494350898501b2176481882e103fe19143248057079e10c414b852f019204040c3807d0732114484e840f0ea6087485f800d23c6025c82993a705be1fdc07789c508be227c687872d1a2901f60258513093214940ff86a1130a03642ec9031073a0e9403e868b0fc2) (ReplayFast.packedGroup 6 0x29ea0f6cad716420b2c6b741e1899e2dea0d0c5fb0e8d01c6438919b034101b632d855b059a19341a1806d221601c20e2c513085d06de5e184610c5618dc3d441858cb636b2040c2e90309006e00d808080a3006c02841b589ea081c5764145a79205120d1c5250191022e2fc848b0115068631e820d2561062e35a8e20830733e496b826282e305340b88181812e134c610417189c6025c0b884d3184505c604b817102fb134c51a4171812e16f40b8805f02fa2c145c381811556081c2ab81d716990606582869f0e82093c4d283ef169905f6269809682e305c404b83cf02f905c63c482f7067205c20a6c5670302053457c4181812e06041c785f70f1906062648b0482ff1b7c15687330d8905f633782f722fa0ce440185db0b3a0bba09ecc2509923032099c1130095025e03e8096817702c405987d2812f02ec07c813302762d7400286a3012d04ee07c813b05964a6461f85ef2026042c606413381f22f1c05d813b187e04f461e817d172e29249908d73227a182c3c5873b0e061c7c1aa834f033a04ca0bec0f902762f1c27c813d987e2e5c280813d183602d4123817d0b022d720bec501172e04f460d8c3f0bde4a6433c871f0c16181432d83a90f3e05fc03c817d17e105fe4da9391181905f619382c325b630e209ec605187e17bc94c890b0ba635947c390d5181a080c6d3866108d226d45ae832b074d02ee09d80f90a0204f405d933715762f1c5cb817d02fe4a640c082b70ea105fe304817f157617ec28092990e7a306c55d879f098216fc524417f972e2aec28091b50c2a4a640c082b709b205fa0c0d299157630e49388091136905fe61f8bf10c2a1a8470c852705aa05fc0df835512be1cca0bfc90b10c105f607c80a8817703e409d817d015206040c180bb236a4a2c0c5817f157216ec55b417f840e05fa0c5ca470b7629120c1cabb16ba17ec96386608303080c0c08abb16ba09b461f4181840606042fc85fb152a29c48da9051139a170455b4181840605fe5e1887d08c105f6545813b01f22f1c2fd8147098e081c309413d827603e409e93370cb62aec0bdca4902f6047e938811e827b04f455d8a49187a2a74123912502f72d743878c3e827b04f42fb866519ed04f65218ab517864dbc11e413ba59203e60d080f9027619ac56d413b93c64bbc58885c70bee0d3457c86551cfe1754589813b049e364c56685c915e621a44b3813d0742144c25e40f9834205ec07c817d25de1324610417d885228a408584db14824cbc9d492ef148a16cc521872f0bee199412789f30cea0b2c2e482ff143a21a449f417b834205f40bd8b8682fb132407c417b867219bc17b85d502e31a7c34c862f126e0bba09dc45d262e2b6a099c24320a207b414f83330dea08ba048c5fb027500de97c8112805f0ac49f140158cde0c8c00a87af197100560bd8015213619bc1918091057605c40d48fcb0016003401b802f0d12181c0cb806319f6118c7348e451cbe05f4890820d24562fe421b8e62805f426c04882bb1f9600dc0b8817b002a19bc01781332242042c0bf413382663bd20bfc5cd1bc500be3378e691c6e3914642912104760834453802f05da09ac7f6819a82fb39a47228e5f00063994528823b0ad6162401782eb1cc24d4430c8e6a81230c8c048417ba1360c8c1f18521012317f414a40158cde426c0bd817d05760ae47fb817103523f2c01b9121002a024408581810842046a048ce451cbe15ac529806309ce138424c8408802b0c8c012817f06ce02447228e5f000639942b58619087239ac51086f9002a399c5254091821602440c0c063146502463038091023505fe354840700ce05644a48a4f020e071471b417d86461a8c1b5417b9dea05ec15d8f5482f73f2c01b81331cd105c615d8ff7035247f20b6c21b1c0505ae475820d1891055e61f89bd16ca4e4c61b40f994522ff407c84cf014903e69d485d701f22be20a6ca2901f3302410685c70bee03e467f8c0c81f33024335842916f9028e9498881063a3ca2002cb2d10060ce48be87750d520c7489282cd252a00141d68b3081170ea49684075859212b2039caf512e202145364071859a49ec268831b0d021fd434c406d8ab6196c0628615046a16ac2d885d30c21006e03e801b03ee22840fb801b0992229200dc06d00e6006c415406f8dce1ce42d0401b803601c403781c3020e23d40b54073803601bc03985ff031e1cdc2e5401b80da006c03780730f9e1f8c32a87d50f96081c11686370a1901b604580a3003607dc038807500de01b443388550faa0e8442e84a9038e2382036c14d011601b405181f701f205b408681570d66223a0b6c8df014a2284357876b2209055e038807500de0c1a0a6c08b00da028c00d807100ea1fac3f191010ee61ca438887d901f31a7c04b408b80e201d404586e120221c8407c806d0d3e028c32c801b10ce1c44447831f01fe233c93e927b245227943fa83d10221022e0a6801b03ee01c403787dd011621520a6c01b00e201bc0a681c302e105363f184c90fcd03e688084f709562372051c0a300da196400d82970d3e03e4360831f24fa49ec1a182cd2452055c27f86fd04ae044414e85a3118503e605180f902da01b434f8659063e1e5c082d27d09f648a2051c01b01460a5c3f687e30036130c3f340a3814601c403782970742)) (q (ReplayFast.packedGroup 6 0x19646f19121021631e40968c7284df196432d8de32242042c34286870c860ba40d981bb02420c5497c85071332044c14e8c75027e04f2092c6590d0a1a1c33d8683194a049464881b302424be40898cfb062109b632c82bb0cb609bc316826d018e1dd4162426f8cb20aec342865b0d0e19ec34182c104da0b1415c836319d232b48908de31ece09ba15cc2bb058209b406386590d0a19ec26681da84db196415382b905f209b2160c06505771964342867b01ca1cfa152c27302621f2463e429f8b5a294214ec65b0cb20e6a032c65b0c8219648359071058209ac0328a5084fb084458d427b8daa018a139c65b026204ac6398361191506d60da8c8e824b1a14343867b0d0604ac0928c5d219a0c42137d05f02161462136c64520c909ae32d86590f6506d662a812b1945069632c8a5082b718b463e40bd85d23222045cd7f1f92362203ac0750e9a35e403a82f709ea1d340ad86a5011606945b880bd03ae2ccc1f7898b0a2a30040d08a8e834b02f403a84e30e99056e26e8ae2829f08b4197414786aa056c399408b828e06d427a85bf029e2b4c32b808b14f206946e1408b836a053c5698075017a1a7c2c4824f163e022c5b68297131e025c4bb855516d1022e0da814f00ea16241278b1f15a60b2c0458b6710d225dc08388770bde2dca045c1b5029e2c7c569808b034b182c5b9414f80ea09ac0a7873304da21a42e586b1034909b603a84f50b7e051c4298a912611053e0a3814f10a62a4439e414f84d601d42c4824f029e23ac429874e829f053c26e8b28829f01d44348717029e4152135c07509ea16fc2c4814710a609ac12793090bf22c9c1368ae10e2e41540858b9c84db01d405e81470d3e13d42df885304d64c242fc87330b964afc4bf8741174509ae0a3807504ce2a1452e85f9187611a2133c11d25d2370a111c5c7160106d6335807580fa2bb405e81b5131a196c03a83270c0a0b0c82640759526088c0da898d04d6099c5ba8657028e19e4330811d1f321c7c59b832b048e01d416b4223840e131a0dac0bd04de06d45498605044617741c38491176905ce350834324522cb40b941b58446051c0da826c84df051c111820304db369c5da426795da09b44c6826715262ed408685fb028e479c1d98b37031e099c5498aed224a091c54484f484cf2f64576826d131a195c0a385ef0cf21c7c1338b3727222ed2133c26d064602f43518707066e196c1668ff9100645f408282670fea0a64379426da09a2f640028b370a2a2bb405e870709ea1c3c549426b895e02f2111c5ef17b105d61118297181219cc516807d18322bf40ba8aa3275219ac2d981e104d647341cf426b8bf619cc3d6826a82eb088c14b8a2d00fa306434f865915fa23a43d6836503c209b405e85cf04de144c43486070f2e05d2137cc090ce64d1c5f0426d80fa3064474836503c2088c14b8c090ce61a7c32c8afd0f5a4ea499785b3049e2d1c1f7899d0a2a1b1c6cb84bc84d7145425e4223814a01f460c87ad04d6078411192be84d701f43358c1884471ccc3a78c1682eb2d1c1f7899c805f01f40178c4502ea01f4854402f8cd600ba0bac02f00fa19ac60e402f805e07b4475807d183a10a4518402f82ea01f46f3802e82eb4bc4017c5f711d601f41358733044631145cd89bd0d7a071c475807d0922479c3718d0106a20e1c1c88b6502ea04e41958bfb00fe49f4369924f0d161a04343868d08b248a434b88d9005d088e475826d0446083495886ee844723ac11189470f6218dc16585c51a0227dc36c89d284db1a7c32c88eb0ca61c6c38f900b0f0e19e42b686730c6619d41c8814d0ade083432589f7087a288a135c8eb0ca61c5c39e91570c6e0834111c22305b1099e18f92951185098e560873c84a7324c63d4243859a13f211eca1f09e908d62fc88fc8327064c8eb819681f71a8c19e906b01f508be9228398845b0de46dc41f78d920cec19b929328020eb4709417f902e0aec0bf41b78d920cec24e849502ff149c40d401195d208b45c68b0b036e2fac0bf8c2d002208bc1018217147608d42eb81a50bf229943cf87a70e2e1cec828834f16a60cac0fb4235836e2fac2fc866d046a19c46194235802208bc1018b0b045a2e343308b53063e11a41958300845f08d44d5822f0cda08d44d5822f045a2c2c32b81b717d605fc61685b30bae06942449347198e1b446734235836e2fac6018b0b02fe30b408682350bae06942fc838b0c6908d60db8beb161600440bf8c2d0c0a161c1c38c330be61242117c1b717d6300c585801102fe30b4302822f0b0e0e1c61985f30f1908be00883271616195c0db8beb02fe30b4302865b0b66175c33381a51de6308c3399346836f2c2c60181b709b6309a0dbc1b70d4a2ba20dbc17f185a004403c89ab180608b45c6865b09b6309c28987bd07de2d4a0bfcc03161628ec085869080232c2c0db8c2d155e08b45c68011183605fc0db822f185906de55781b7155e08d461384db180508d651d8b0b040e4bbc0d2805f0b9e155c0eb8b52836f06dc60d422f8b8e28ea116c66b15d106de58585fb036e081c51d41f7863e0b3418088bd120907b60fb81e183da2e0c9a2932f03c202920f6c1f703da2e04977934483db07b40fbc07d170907b656b81ed0c121e4c1a18b21059635bc4fe41ed8b1227f43a581ed049e) (ReplayFast.packedGroup 6 0x2f6c01289b5181a005c17f8c3d0bf207145f8402b9872009c5ae84e50275009e003802506460b3419a8ff9230e1a8c8be880317961fd41214025800e2aec0bd8b14802f26d458a8c0d021a1a445244015882a105c48083c10761001e00a86830d0e001c32d821d007243cc0f88d6c800f001c081807d002e196467d81db002a196484d8f5905f1001e00a86850d0e0ebc34180070d0e009414a807d0cb619640ad4025a1360052011c481051100560158015000e196c32c80330b12009401f8c53197e32dc92f882d205e1adc01183cf1aee177c66d4023800e196c86f80611952008c0138f67022a320201fc007005600fc05e8c52804b001c01281f121e6010c629813519010096019858900560054003865b0c821a1c32c8683007e334c6298ca9196e00a40f380490b5a009466d8265052a12c46bb8923009e0f0c35b85c30ad640bc6f18a3f199608a402080a7076210c426180988093001c654802b196e314c00a925f0cb200cc2c4865b0bbe0f3c024403f800e314c6548239196d00960158007044a00fc32c865b000e32a431685c3004900fe03e826a8067001c32d8659006500ae003865b0cb200ac019c5d914a2336a015c0330b1200540038cdb19a6314c2cf859d01a6333466f83dd005631ac66282e505d2332464682a3034e01443e280f1199500ae0038cdb19a600ac654865b0d0e1964341807f052a00de03e862c8057001c32d86590056219401f821d1996008c6358265072d00ce0038c53002a334c1fa80750b6618642d38cde8057011c4324015800e314c01580150186001c6548ccb047e15ac012c65b0cb2203a00ac02b002a0fe40198037004a001c06080650196045c0688c9f0e0206a466b4117818600ac003865b0cb23334654823f0052049483e40cb80ca0304061802b002a0fe4003865b0cb2126422580cb199a32a411f802920fa16d40cd4065800e01942208cce80cb001c03280f1888a333a032c65b212e030c015801507f200cc01b80070d0e1964341829500ca045c0ac8ca918d632046d0807304fa208a032c007199e1a1432d868706ea01948ee89271016065a01bc5b30c820ad42d48126802b00540154033805616cc32d86410cb20a7a015c67b005611dc23a8694805703040da83cf0186001c01980370262101401580f102561adc6548007196e08e40dd412b800e1d14817812b036505b603e8abe8257333465b8ccb06da08e40dc40f1818606d40d280c1026203c40958007026e327a095c0e70f3503c61598405000e1a1c341828d036604dc00386850cb619643418c9f035e1d4c316827b015100de0da800701e100ce0da800701e206d40198413018632d42c481a5000e1a1434380370932209c7f1816d02561a4c0cf40338b1200ca0d2c0c3000e069465441b3800e32a20d2c00718a606cc0038ccd036a001c0d2840519b506960d281b3036a001c2098ccb079e1624003836d1992083411c8cc5196e167466f8137193e09b406590291902204c0e8853f0976335a136c2a3000e01440d382e91919083601483cf0b12001c0dd86b70e8a40bc1dd81b908da32dc2ce8cde83770f3c0038061026e032c64f8135205232020dcc1e723d906d60d9800718a601d400383e1199906ce098865b0cb20ffc2ef41a9800e032c66685830976074464040cb800e032c63541a5800e336c019c65b0cb21762015c02b18ae00cc6284131800e336a095c7ef10bd049e32d81a4824b162452840f187fe336a061c0c1017b02f409a8007190103060038c52817b196c1b040658cb60dd422083b0802f3314003c01700ca001c32d865907c612c462e40658182001c0328c6500ea4f0405e4065800e03047ee86850d06030c03283c48187005c003805b00ea196c1d583ea8183001c632800700ea03041f08cf48183001c1fb8074817b0fdc1f68cf0805700ac0148cae80cb1f7c2284017800e319200ac65b0cb212c2003c015000e01ec00b80771a3e456201bc65b0cb200c46e487e9041a22bc6184015802a00dc03280bd06c6030406140bd81ca419a032c037002a02f4032865905f21f94060c6850d0e19ec341812f026a323c2298518817b196405e40658cb243a4201840b2136019405ec3630fb5019632c82f9109e338c42b40378d0a1a1c05e80372136178201bc0bd018200dc6288c9b00ca0a9201bc015017a19642d9803701e204942dc8659041a28cc51f8a250216129c2c78a56824b196c32c80639862132460c40378182196401b82f900c603c633d8659150e076a060c6850d0e33949bb4037806e030205ec015017a044c32c80f1024301f467d40f18d0a19ec32c8c4b129629d2061c1130d0a1a1c33d86590d06146462a8cfb01c23fdc84d81a91296116c0ac40bd8186044c34286870cf61a0c05e8c790a3204ac1748c72817b049c09880bd1945030e02d865903b61a1433d81130a9e0054342865b0c8219ec32c8549114606ec02e8b5a806f315465186850d0e19ec34181b5026206cc28c80f1006d030665186850d0e19ec3418c55036a04c43e48518802b01f4322826d0182030c37f801506c60d7467082f080cb326c3428687026209cc63e81b3024200da00ac26d024a1bfc15d86870cf60194137801506ce06e40da426f8dfe1a14343835904de0a741d782b9191204bc62742b9825a04dc626429d8cb6)))) (q (q (q (ReplayFast.packedGroup 6 0xaa4352839327622ecc3468293005a4cb434680c8805b00b429a90af00c900b603a86a5130a25447fe8d270246228a009c003055219ac16240038a3e004c145802d0006067c071c2970a4e068a001c013005a1a940718002809b28e449e8a1b144e08044f040038006127c73f80130516147c01680b1015e02cc8188885009a093c14b8182809b1a9402680ff0d260b9415e811081ff1e4c2ca859d00ae0bd2026c297059e0b7c12f91f4800702cc058851f002600b414582970726000c026860501fe4cbc03a8951027a0b340c140ff9cfe1a9412785db03fa066a026c51f01620e4c0098003206203fc016828b0d4a049c032915503120404207819b17ce0b8c905804d07be286c2648a18820301d4239895081ff004c4dd8607093a000c0f140898226228a009c0130d121a3414685150a26147c0478b2d0112024c292926f0a0a06d2044c0130d121a342898515051a351c04480b101930a5c8aa84250305024e06387912609023e06e85391c3249bc23b8a1481131a9499786c909aa0eac2988065a65e01d43648e7f12a2166c2cb859f0f260af41858064807719ac68140138a3e22142938525011202c4540909b0d4a147c44285250a4e02240588013052e0324181803b0312023c3a08e7f0bb6024c1ff81990201024e35280130e82147c44285250a4e0224058829701920c0c01d8e7f0bb6146c2d99031002e153c0cd819920520b84142860907be19cc04984ab099228c45178241143100ee352838700261d0428f8297110a149c2928089016203241818e7f0b66005c3398a8100760a143048093099205d451881411431024e0088a3914361724513403b8d4a00ec009851f110a149c29280890e8239fc2ed8d812052066414282b507bd022e18f80fe81131d4c47880c68027147c44285250a4e19ac14b86a52136004c4d08bb90886037406480c701120f3c12880cb0942024c0898a810d4a0a5c6c683cf1cfe40c433583cb03760204173827f011607043b39344838314cc69f872d023638ca0ddc3cf0cd60f2c3528101870a1d0a044c8850a4e1a943358013134239fc84d80750bae4cb424c858b0332228a009c47d0a9d000e596866b0d4a00b468d82971cfe06ec03a932d049e36342eb852f00a629cc001909720c5000e145915504ca299c1c3811307be000c08d8012805b1a247084003822601d42eb811b0772000c080802d011238740978d2483772cb414b81bb06861b4c18f824f0f263e340d941bb85160f3c0da8525052e2cb406480b1030506d645d926e80e32b640da8b8b037618cc03889fe83772b640da8b8b0c7a27fa0dacb8f0ce217bc56c865703822ddc4ff81ed036a2e2424581c50b6616fc008855b021611ba0dac1ed13fe07045bb8ad903762e3c3388189052e06d4977801712f601d420d898f0b9e0e2c53e82bf040e3d6c7b0857b1e1907160dd85ef0ce245d4304860b108200420e0cad913fe07144bd8b8f0ce207020e2cb8f00f249c453e870f164507060f681b5821a06d20ddc07d172106d63488b8b036a18d48f383871646369c1cf9013040629f43188d6120b2093c5c841b9852e005a0dac5ef171d001e003822c8367001c1214173800e05ca0c1c0070305047e003811e835f001c5974111800e04420d4c007084d069e00383d0834b001c0f9419b800e27c20ccc0070c19060600387b482cf001c0b3417d800e4e5a0bdc0071a8905c600382c282b7001c5e44057800e015a0acc00711b5053e0038628829b001c1bf413d800e184209dc007038104ce00382988263001c8bd412b800e1d72093c007214104960039000822f001c94040f9800e1b1a078c00721810356003935681a7001c24d40d1800e4532065c0070f2d030e0038fec8183001c8e040bd800e0df2053c007050d02660038378812f001c3474065800e1932030c6531219014e997813280a30e844b88ad1273e2c3a027c007059a49c404a92cd029d012631b867111d62e6c38c82d88067143c00bc0330cd6005a020c32701a9005e020801700ea00cc26f81e080830f3c04b4017802e0104589814d162210040194041802e01044f185ef0b7e182c30e87a10f0a025c0298b048083005c475402b8b8e174200bc14d0066010401581810ebe01d400b84df153d005e01581810066263c00b402b806603e401580a5098a307a01fc2cd007d010602480411482136c5144049812e005c02085cf040e0994122805f0aae49c4360404182e200ca01fc2070cae0b1a019c07d0279009e2448074802f025c00b83cf09d211aa00bc01709a6269200bc17d0066041c01386a5002e137c0f681c307de0d542e78b430e66150c38b8bdd05ba00941038a9e8067137c57c4027804e00ae2728096804f009c00b8b93074226c41f786c0804f001c04b834300fa0b340138c39074226c43c992170c1229042e7802b007e2aca015c2070aba0d6a013c07d005600cc01381c7008214043a78c3e8083025c2478343242e146c29b90790efd00fe369819908ca093c2d186fc804f259c32b802680671de404b848f068600cc49f81c70a6e132c28d9217184900ce3cf8733091e173c1aa8623038e17bc4d9402b812e0d0c00b8b9717261e4c24786091402173c015879f0c4100ae00b8adb0cae1d3c5ca40278e9e26ca012c007096d005e335807d00562c540138b5d0596) (ReplayFast.packedGroup 6 0xc0068a67002616cc14b80170ce620a400c8075151a14ac6ea84bc803340c473f883d0c12003453380130b6619ac00186a5265a00b400c8053074a0e741c987e10e8500660df8609070e0a5c00b80190726074c1589151017e274c4e88141138d00666ea8829002e19cc00c821f0d5a26fc4e8891d125d006650289d9126a270c0838834802340c473f800d14ce2cb4009866b00060a5c19582e706920b7c1a18099002249bc29280190bae101415f8023007606fc3a98047017e098496b8124808f37544148297002e19cc81b89c28077228c0228064804740c4001866b1cfe006415f800d080a175c16f809905ca0b9c53380130046019402283de8047000c8188e7f001a006433582bf05ce0b945338013097e01c420285d7079e0044937852506920cac5968387052e005c35286630a5e06fc29d875306a61ccc3b180230726014c539805907be12a48d1402380f602fc41d4019802249bc81882e51cfe0034173832b002619ac001807514ce16cc14b82bf0032008c269807113960fc41f98f8a80470afc533809a80330a5c1ed8fd304b50046001866b20620b9473f800d05ce0cac53380130b6618243498011036a121462f8019097e01c49a6834e80331a4c0da84771cfe000c3358c5f20620b7c1a4800d05ce004c352804708ee18241a48b2d0b6600b450a849502fa13aa008c693000619ac006903105be02641728e7f05ce0cac53380130b660a5c00b86730d4a175c2028e25188e0afc54b85470a2a06fc3d691dd07be013481b84ab011d00368188e7f0d4a00440068093132100360088019000619ac15f90310046004c352932d089a2f9c16882e105c6003408a83de80230064001866b057e2cb401180131cfe16cc3528663007200ec03a85d7265a127c24b8081002202dc4d0819904b5004603a8497093e12645968297002e19cc29786dd210220bc25f80590022231c2e488f881271b242cd81190279020649b8231238d00ee8188e7f13ba020417282e101fe2f2a00cc0231cfe40c4352803b0a26006401c854501920384049801d001a0b7c08a8793147a166c0254019807639fc3528499093a029c365899100322a02053c023000619ac01d849d03f2126404fc35700e900ee011866b00061a9401d84d525de01d429a82bf06ad00ee818803b0c121e4c173926f0006008c3358297057e0b7c049803901373f4c0a24093817a038201dc023002639fc2d990310cd6000c14b86a50076145415f8b2d005a2214292809f0072153c7dc80e103a60034905814d0126026c3f8409f852e005c0018e7f0b662a5c3d684850e3900ee0018a971cfe16cc14b80170ce61eb48bb803a811f07b408d852b140a07ec4fd403b804639fc2d98003052e005c33980391f722cb4047803b013e151c00680e0811f044c08d886b1b86271a044c65722e100b64008805055a2062011c02308be39fa011ce7f0cd61a9401181b101be32647f481d90bae4cb4025851500062a5c3d6866b005a01c426481ec805b39fc2d98297002e19cc25e40239cfe252c352898527621a3428a854700460a5c00e9335005a000c06b811302e61f5c053402d8012000c0168d3725de01a2016c00301ae19ac73f805b002616cc01680750bae0222011c66b00062ecc2a385250a364ec428a86a5130a035c73f8b2d00b6004c2d98297002e4f4c9d68023014e265c19f8d37005a01d4996808f0112255420c81a909e20b243b6900b0efa0b5c498896d1eee25aa053d3b10a2a004c73f800311ca058c6cf81651a0e01d42eb80a680474ec49d685470cd639fc59693d30a2a000c352898501ae016c00985b3052e4cd401185d70112058c6cf81651a0e029e0e5898881130afc69b808f01123c3a047c2bf1e11022669b89550866264c49c852312c1008e14b93b10a8e12d43528985165a048c9e9851b0a2a1a3400180d71766004c03a91bd11ca008c69b802d805a3c541e98f16805b0f641f28f1280470a5c4cb91bd0006035c009866b002e1a9426a8585057e19242af80d104c2113c4ac894f1b5e255a009ce7f000643ec812821d0af6004c0648039211a045c25993b08027000c73f821d25de01d433582bf0af61a9426a902520720f1c1ab40038d4a000c011801300ee023c0534013800603a47b380d324de1e4c0de829700463f4c01685390246004c04440e98046034c93785390a4a1e4c73f80030c0a15ec074849d26fe2852074c0d3004649bc352874125de39fc292879320621284173811309d5034e011802d000639fc14b86a501d2040429c811109aa4bbc30287410aea15ec23b90310c2e02c4250845901a6061417188a28223000c7b383e7052e04447eb81668223000c08085271ece048c074802d11450406074802308ee19ac3528e190a921a243468d2d0202127c50a410181d21a942a480231cfe40c470c90d9000604041f38f6727a2176c18584b30261040607486a50a9239fc8188e190a2a1a24001802d0aea061417388a281d3008c23b80030d4a14fc2a09219110a459c023c4d50c2d008e02380031cfe03241f380e1004649ba070c6a507d1032635284d525de14d2023c02d0072000c0238e7f0af6088414b81a480cb1a944c283b0807325442078074805b000c14b8039034a0884977852080270c9c9bb40038006004c06d80e901ca038405980af0156)) (q (ReplayFast.packedGroup 6 0x6e433986a10c120adc34d4051811600cc07888eb00a2050c0698193076901460a180d3011634cc02880d722c21ccc0dc85a10741014602881b90061014601980f10286034c045813f00a2034447583230d46049420d92b90ede1e3c4108ae90d92073c0bf81aa80a3050c06986751a661eec80880508067050c0698675011634cc3dd90110362053c01980d1027e092489d41b18286034c69981b10116458439983a10b42035a0d8c14301a619d40458d33024a144c35081b90012035c08384ab1132146c70c8b2d0fe60cac24a82da80eb0f6403a41ad87ae01d202fc05f00e906a626f8074834f123c03a41a587e601d20d1c5cf00e9057e276842a82bb13b40ae415589da057a00bc155002d06862888016833f17543e840fb803203ea0cdc0030f55054e001815282b307dc1b74143863e050c0ac80308287050c0184195838e08d20a1c0f1000a0a5c00b841b032a018c0a18005032a03c414b801708aa44ac083851b210d0656302831f032a0e840b8807a832b363c06841938956041a0a2c6570e7a1ccc2d08144831303ac07485610d4e1b4a0c1c603074646d4684406183c20184530418187421b042be866082fb3c6478085911e350566303815882f73ebc075401598de005203ec07d27ed018e03e806280a301f4028407380fa01ca0bcc07d0a9505de03e853c82e701f40d6416f80fa283a0b5c07d163905a603e86aa82cf01f4621416580fa37a20b1c07d1799055e03e8d9c829b01f46c1414b80fa0c220a2c07d1121050603e924c827b01f4939412580fa21ea091c07d10e9046603e884a822f01f4603411580fa2d5a088c07d1855041e03e8b0e820b01f4592410180fa2f9207fc07d153503c603e8af481db01f45f740eb80fa2de2074c07d17e9038e03e88d281c301f44a440df80fa26da06dc07d12b5035e03e8ade81a701f456840d180fa2c0a065c07d149d032603e8aa8818701f454140bf80fa2cfa05dc07d14ed02be03e8b4a814f01f44ba40a380fa27e204dc07d1449025e03e8ab0812701f451f408f80fa29b2046c07d13a9022e03e897080df01f44f5406580fa282202cc07d135d014e03e8a32809301f44d1402f80fa4e12008c10b23cd001603e801100922e6c0298b6505e601f4002804917361c1c0298b65063a00bc35182cd020a028a029c07d00b100be03e829700922e6c351801100ca014c0178b6480cb01f40248b9b0022014c1b78b64805f022c0fb8cb2800b01f452b816b005e311403e8049173601940028b6480cb01f414b801700922e6c3518011137a23ac17d9051027e1c543ce90112582055a017c07d00c60044297802e809301f4475806506860b3402491f3027200444de808d188a071c60e806f02dd012603e8011137a023462281c7069a23ac32b8ac501221af4024408d80fa0a5c00b88eb00ca30dc2558011137a0d0c3a886091c32146c94c82cd0cae01ec562817324e605a434583fd00c604e418d88cb048e296a03dc3430ea22cb43508297059a47cc04584651f1a04cc461406580fa2d9402cc05900a6311202cc07d21523072029c07d052e005c35088eb002226f42aa8c1c802305dc03e806500222e6c2848053052e01ec02c8ac70712052c22b405980fa0a5c0088b9b064a0164350807b015e22c406d81aa80230044032405980fa01940ea805880cb01f403d8b6511d6014c562806304224144805820b00fa23ac03d8d9d154d014e03e8297002e1a84475807b16ca0b2c6ce892d00a61d040318a81186e306c2558d9a80b32e6c008c059002e01ec0084059852e05da008c07d00b201e45fd8b651b3a004462288eb0cae08248af848b23ce1cf43b881030f3e0074032915f0eb20c9c09c819507aa01fc0df864f09de08d202cc07d16ca23ac56281a114ad004603e88eb0cae0a5c3508741002e49cc562811d23ce1cf400886790656040c39990110e260d5402c81bf02720bf493f818c80f701ec040c07d041101ee03e92cd2532005c190927d02720d0c47580112022016462280658e6a30da02cc07d1c32211461b4053815e02ea026c51702a2055420640238d9203b459682970a2a2a040e684950045012e0d793ac808f4634408403b869a02a2011c08d077e064a00ec67f118211a200cc325003205c4829817880331aa428a82790195004e26280748023195c3dd400d8272091c2f540098c0e144c0614003801a39fc001838d06e60fec3e84003a06239fc0068b2d00221e4c00187c90246015c1718009003a15cc2ca80f100960ec2001c0030cd639fc00882bf242e00345338b2d00260064023804d0046144c29c91af022639fc075803b07bd013602380110f2639fc33582970b5e01342ce8180809b40c402380110f2639fc41e8019001a299c00982f50c9205ec1ef4047803200443c990311cfe00345338b2d00261454011883d03a600ec17a82d126b60f7a01dc793260616740404023803200443c990311cfe003453380130cd6000c14b86a50a9e317c011402d856a230a011c25b114631840d3401980221e4c73f800d14ce19ac00186a50032228c08985150a9e317c0a24019a06219ac0018011242e146c3c98e7f001a299c0098297002e1a9429f853b107a006426a81d70af2025c12a832903a6038c21180bf138e274c65e92531f51006600887931cfe485c29d853f0cd6) (ReplayFast.packedGroup 6 0x158439985a1023e03aa00cc01701fe006408f80eb0642026c078802f007d006600b80f10cae03fc04d816f005e158408f80a901d605ec03e8f9901220cac574824701d20b3470c92b30fea493a00bc11f001e0afc1a1801700ca023c06b810700de048c0458073040a006402a83a100ba071c04e4055803200bc0dc87511c3212ac304851b00aa1894444800480ab3ebc02a8aff07fa3ea424684870e09019600b8343005e195c033820700ca024c07080190122015406582470372386492784ab0a3604e41fe4067805e030c00c80db0cae19e439d85ca802f0afc017806d1956329c03d844902d20afc6558ca700f61f0435a818f06860b340548f990c0209d412380e100fe0c4c00b804d0d16019a03dc08f0c02022a036c34301520afc036923315d201ec047808b00e631a4042407b8cae01ec046808501c101ee01785bf002e030c06d807b03721d443398609011101ee0b6814b0ded005e2df8657010a01f4339863703720b5c00b80de801b001c01780bf01a602ec0518207001a2ba42df807b00fb16fc32b80ab1b8501ee339863703720b5c360801783161c6a006c0a301a6055c0c880d30176028c32b81570cf21c7c943863b0f82081c0c782750f1e1f0c3b880050ab6003421a848b0bca1b0430480c7037100360ab80d30176028c103800d070e005a00ed3c51962055200bc0d30176028c10386570c021f0433c81792796005c053818f0e76040c2d98105003a09d41aa857f00fe06fc3458196802f034c32b87c10d6a4dbc30f400d82ae001406986570f861f047cc87590d6a178c8df4007805e001400380bf02ca034c32b86710372106c6d287c10eee1ad44108ae90d42034c051863d00c601343028d650e82080c0538da7015d001e00b800702860014338802f001a06e403d807d028a246a03dc31f24f6091c3698139000e050c32b802f0ce206e433c871f0f861d940c49013016e18ec81688fb086e3d9448d400d8286195c00380050ce200bc03d800d083602b40c4400d805e0c7c369800d24f5033e3058ae880f7001c03d40c78d421a540a092bc80eb352c03a8d48802f0c7c33580171ff20cd40639293019e1fd40d940c7866a449412b8972816f01240f68553014902d62f78004815b040408685608157182c0024085810a0afc6368600808f4dbc0dc84310c121a8432b82fb000a106c89587511b22011c19582bf02923d1412580c28077159c01d40958ace049401881b90d42050404a80d7001206dc0e78984812b023c01881b90ca619d469987bb0eee02ac28d83fd015a04e420c80950c1202d444c9007011502d629285270d4204943d280c6815700c4329817f012b2354002402385f600c404a8ae90d4226b4092816b1b2202ac01183288157156c30181b90a260bec09281b70a1200d40ff808b030a057409f8e26812b0bec878800502d602d203cc1710061017606b808b0326146c0ca401d834219cc87886790e761f0435a867f00f200740f688c1069d00760d08673003a43c43dd901100ba025203cc515034219cc87887bb2022017400e8079012b22fc00240798916029200ec515034219cc87886790e3e1f0435a8689001e145c33f80f1017e03ac330820308d2007419581630d2e182404d8cfd0112018c2df80679aca2ba202ec5150342145c02e80e90a3a03b202ec5f90cfe146c34c832b21e214540d0867300ba14747d78b9880bb0174083404f81fe026c078870f017d01360d180270c4500f601e851503aa4f148838832802f001c95a400fa4e2001e190800709a2091c93e801702720014007806300f2182485b851b0be2019a003c4d104b2095c123832124fa0544166834706320d0c0078607012a145c0278493000e0134117407780ee3302033c1eb1b6a0402026d405001e018c002804d1bea1a72026c0f90156260c0268066815703940f44079801e018c238800480bb11a403840378c7a032a007c3210c0a050c03c808100ba003c01b80ab059a48a426890b7068e091c05b8ae91ac2261c6b28099271e19f205bc6090cae1bc400240ab864202ac819925c8157086410b832100ba003c01b860502e202ac1a187f9049a4132055c217046e276a01bc605015602dc14892930589003e1908605001e0e1c28d81710286195c002807904a619c420d91350f2a0292007c079008e0c843028171028600140408037029a106c30280b308fe11d40078ae91ac23e1c36681631b2a3de40d68f7c806f0c843028171006d0536190860502e20d0486e405d802e1b4a007c60b0ce21b94007403780f2094a00cc6710009002600c8009006e08743c09071077a200a00cc063029a294402e815b15d200d41ca801882b72ba42a88035013606e402984a9088d01769b7803500c62ba40a68a51006e44742ec87830f3e08740be872f0c421e040ad90cd00b905f62ec8a51006e16da02ec66b15d229440d5805d082a00dc5d5817c80bb41ac8ac907100ba24020d5d06b22b241c485581ab00ba105a0d5c66b14a22ba400280370c163c6a00cc01921e2014201ac0350cd604820c8c63d00c5056e01380f0806b040c01a404788f6057a01ac1d5064a1aa402383691eb221240ea8515064a06440ad828f006a4db445140479eb2212406e86a90a2a0754266804683270144047803103260474018832b1c31064e33981b882ff))) (q (q (ReplayFast.packedGroup 6 0x8dc09980588043072426d804e803700fc00f80011ae2018403382a727aa354c089801b064e007417282e10086008200dcbad0afa006c0364061854e42e411b40138026142a002c01300c20012053c2a90009028e3af80048143099c002409da612001204dc3e90009025e0cf8004812b135400240938026066c0024091a65a0012047c0130ae1023621d80048117004c3d1408981fa0012043c0050026054a042c0130ec10206009909880ff004c4eb407d90d2001203dc965000901e6009855880e7004c4044071802635f2037c01309e501b6009852a80cf4cbc0024065a6060012031d2ef0009017690b800480b7004c86940598f26001202ac6670009014e34f800480a31a94002404f802607b2026c01315a9012600981dc808b004c4ec40438baa0012018c013057d00a60098a02802b175c0024001800a175c00a8031008607bc83080010c0a36645b7850301ee03d401492b322a500c60098005006235c415382bf213243541868d3880633f6c05893ad217203dc07a860e802b00142eb8015005e00c46a940158026005415f90fb275a35c200ac0050c0a044c19385d7131e00546b883af1fb6415c0d080b306f643744b24015a19a0c9c1408015000a004c141935913ae1bfc3b0937720be068407b80f521ba4acc4b24015800a004c20b80470d4a011400a8761087d007e00f803c808f19a40024021882e001400982a721320afc11993a9008a2edc04c8021256604ec7b382a114224e9c6764029808e3e1c0248410803f001401f801d0baa00a402682e9009e004c02d89d7054e04ac11b8bb7003e001a027c12f1d4500a601f80290472001400985d706c201447878761009d00a600980050baa175c2d9802900a6483c399879f0c4618842fb8609140a4b9c1a7405393d2279c2fb930b103900a601481e700a61bac376902f0d723484050822680a7004c0f380290b66014c10a8265057e1b6a029c1e70bee00a42d980530bee188c3cf87170ca649ac88840538026084c13282bf10b50146002875f06c2013c09784531d25013e09b8ee0809b04dc0978ee708a63a62024c3cd018a08da023c1ef27aa41843028577030a0354193821b0f9900fe72d8005002600f400e866722d2275c0c382a91afa0094692403d9cfe001201dd3a9000900de51384db146d00d6001893a8067004c0384027804e3a2a017c02f1e7a08fc6af8031a19a0aaa017c23b047236648668f62804f04a40968e3e804b04dc09a8e3e8047000c4b1401da062001200dc1c91a95006634881748007001400c8003001100660028af70032000c05240198026195c0f685a10e661d3c602401780060012009c66b0009003e36183a0801b03549ad4009899e07d2003c3cd007100160098007001a001400b80d3001e00240184017804602540314013800e0034002814f21e2145c019400d802e0014878800701a2014400680d3020e004c0188005003225040544017800a003c0b0801d020a153400b832702e2003c0b24017815e43c405a80bb0036034c218873d023a1ccc1aa8017033a1f040c784491f3209d4087829b019a021c199872b0d7d00762a68007001a0c9c03c400d801a008c031401b8ce606e40b240198d42009200bc2070145001e00c8017003600240dc86a1000e045400e8116803700640908017037219cc3508007000a006c012805900e2025c09e82688037006409080170372001c00d811503721a8400ec55500b1006e05781ed1a2e012200cc017000e045c00286a101f249c408a80810021005e003811109b6001c08b4009800a144c35080c102b2180c0044007800a076c55284c90d422a1c0df8007000a144c24c86a11b622a1c2f685f70bf6049c03180c918b6060a003c1b90ce61a8432b8005000e479c057802501920e7c0294007837219cc01a927903d90016002852f03b5001600b8019000a006c0318455000e00740dc841b0cea36943e390110c12031a00ec00701e2088c04d401b8d42001c0178741003603c405691e680371a843a081b9000e0014017801b15d243c4028855b0c0a19d43e08a5f0eae16146b28387004e194200dc1b90836001c33a802f0c1620843c790430f82022c31386768033001c00b802f0742198410180190b66006c03186052426059c065401b8742001c33a803680330e8401780070cc219d400b8005006e080c82186b501d219d40318605019601340448d65019d005e00382fb002e05cc003802f0032006c0bb91e6803700640dc86a1000a001c12586570cea00bc82183a91ff625f433c818f0f1e1ccc195871f112a3e742f480e301d6107419685ff06aa083c3db401981ae06e400280f10836001c17d816b011e1a8433a90f10e16469c08e4017800a001c00b83a102da1c3c0654017800e001401781b9002e092c00c80f10036022c09f8db480370014003824b03720bec017851503aa03ec00d87990e2609c403f801c803706e4002801901e2106c003824b0d460bec1158f9d15d2182436487511b22057c7a583591e890066003824b006a06e417d905506621c6c195878f0ea218247ce804e802f00d40dc8007005e023c07f8119008e415420d871b0e2a006c3c7901101b61794192851503aa18e427884f70a3604e401e400d8076035a003c007001a005c07f80f101360064339863703724a1c00780e90e2e) (ReplayFast.packedGroup 5 0x4db40328059006a182425184a51a662b3c07c80630c361eb4131879e8013007400b83a100060034002802d007a014c0098a6711460b9c171936d00ca016404c803321a21824012848b00120114026853301f24122004c03d0012018c1c385b300a6087c00d80f914d2296405c8a6a804b00946a5401ba702002403183b08027007400180050026426c451803905ce0b8c05e87fd00b1004e00b83a1000a00f40c6936d004e069c45184030072002c4f64003803a001401e80170092000c17388a314ce426c4a5800b13da007400182e7002e012400288a308be00f2001c05300b2000c15888c2800700f40018015005d000e02988c301620164021834b002e012400280030332228c84d90a50515000e0018017009200140188012801b00b401e82cd06860224032805905ea191c0988e7303c90016006806306c2014c048920b217200b42b2804b035e02249ad90e3055e0014145807f014e016c03d809b00710016016800d00c6014c04890b9241615940448017003600340318053012200b401d90b924161594044810309b6107c0ba8019000900ee0068063158200b402980912172482c2b280890f5a00f42d98aeb013a0114027806d0dad00369058017007a00348de8037007201e404f4037807a014c04b8be6805b0074172803d00b21674029802c806b039c06e818c8067005c04280a701020632011d09b0d121a2c2f040138116223471a400b814e01c2001c11304ca004c01180330062320c01a800b006e011c001400b84ca028c02f8d1923b601a4035852103be002c058825c806f087469b8e42806b09940188c83006a011c49880370076019c05185b3128a15a44a140478bf6070c58b40338026044c13280310092320c71a806f073e023a011c04f099200ca009c01300aa25bc2fa867102360994011804700a2019c8e681cb00be068c7ba93e480a3014404a40558b32046c1328023107216fc04e867112dd011e972800e808701fc1de401380260424027403f8392013a014c0170d82273c01486750141008e32a8657004500de0d48034805f005c3a6401f9392277c4f785fb04ed006e55e81808013069403a40018012014c000803f237a011c04a86bb0072482c04b4009800200fc00d91bd001200e200dc03f0002014c023800d8d7615cc0064009a4160f22000c01700021ee401b4007802e27bc26d86c08003006c01f801f0012000400e83610226482c6a9802f00aa35c401880f923ba01fc0218006801300fc00f800106c2426c8668fe902264eb407993d9002e00241938294801343341b0800901b23c3a00dc03f003a006c7ed80b1275a42e407b80f505ca)) (q (ReplayFast.packedGroup 4 0x122c0464005802e0014007810b25ee04d4031802b02e900160018009037e024c00b8085010e039c005807d000a00b407782030e9a018c00c800d002e136c36080830cc1002e002802d007a002c0858001002203bc8129049006e00e2008c657001a00f42d980070052069c8f380631ba9002e00b803d0b66029402783550e664bdc26b80630dbe05d2004c0030012005400980110016195c002803d0b66006c0858e348037013c650809c80230074009800d000a00f42d980531146006c1738c7f26da001c013806500b200cc00882030c12009400f4013803a195c002800d007a16cc02980211146006c1738c7f26da019402c80330bf6004c01289c909b600a2010c005007a299c84d894b0046169454c40158012000c002803d002a299c84d894b0b4a008454c80238046002c84d8327108e010403183708043003400b803100421b02018d1e7002200fc0074015803a195c002800d005a00f42d9805311460b9c63f936d00ca0164019860900260ddc01280070052007c0e48011002a01ca013c00d0cc2001a012c18d07aa0c9c03b868927d5005601e801525ed0026004801700420e8200dc005005a228c9b680330a66004e00e82e700ba014c63f803d20c61d2402b4009803a001400b8003001a00f42d98053001212144a588a305ce) (ReplayFast.packedGroup 2 0x2014c048802e8003002400b81bf001a00041d08d8509b6018c57e804f159219d40a34001802e002404380e7010a024c0df8003001a002c03e8005000e003c00091e7047a018c5b1400f801a001c33a8657002e003c0858a190bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26309 : (runProg 6 (evenMask 217) (s26309,get4 s26309 0) p26309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h56 h64 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26309 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5119 u84 84),Z859,Z859⟩,⟨Z1851,(R (R Z5755 u106 106) u107 107),Z1851,Z1851⟩,⟨(R u62 Z2792 62),(R Z6990 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z262,Z4376,Z262,Z262⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6126 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z7190,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,⟨Z3512,Z7499,Z3512,Z3512⟩⟩,⟨⟨Z687,(R Z4992 u106 106),Z687,Z687⟩,⟨(R u65 Z1703 65),(R Z5611 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6849,Z2608,Z2608⟩,⟨Z3775,Z7825,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4175 u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5142 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5790 u107 107),Z1897,Z1897⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z7053,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4431 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5270 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z6307 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7241 u24 24),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u91 Z531 91),Z4687,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 Z1536 126),(R Z5511 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u63 63),Z6741,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3589,(R (R Z7578 u24 24) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5017 u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5655,Z1744,Z1744⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5165 u84 84),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z7080,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4508,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5299 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2215,Z6469,Z2215,Z2215⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4914 u84 84),Z615,Z615⟩,⟨(R u91 Z1591 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2495,(R Z6768 u24 24),Z2495,Z2495⟩,⟨Z3633,(R Z7634 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z769 12),(R Z5059 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1792,(R Z5678 u107 107),Z1792,Z1792⟩,⟨Z2675,(R Z6907 u28 28),Z2675,Z2675⟩,Z3876⟩⟩,⟨⟨⟨Z164,(R (R Z4278 u90 90) u107 107),Z164,Z164⟩,⟨(R Z1074 u117 117),(R (R Z5198 u90 90) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),Z6031,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7130 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4562 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R Z5352 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6538 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3451,Z7406,Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z4941 u90 90),Z652,Z652⟩,⟨Z1644,Z5570,Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7721 u24 24),Z3696,Z3696⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u44 Z1827 44),(R Z5711 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2729,(R Z6935 u24 24),Z2729,Z2729⟩,(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z5125 u84 84),Z877,Z877⟩,⟨Z1860,(R Z5762 u106 106),Z1860,Z1860⟩,⟨Z2825,Z7026,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4384 u106 106),Z270,Z270⟩,⟨Z1121,(R Z5249 u107 107),Z1121,Z1121⟩,⟨(R u56 Z2042 56),Z6174,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3207 126),Z7195,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4643,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1475,(R (R Z5384 u90 90) u107 107),Z1475,Z1475⟩,⟨(R Z2345 u125 125),Z6725,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,(R Z7514 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z693,Z4996,Z693,Z693⟩,⟨Z1718,(R Z5618 u107 107),Z1718,Z1718⟩,⟨Z2613,Z6860,Z2613,Z2613⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R Z5149 u84 84) u106 106),Z940,Z940⟩,⟨(R Z1920 u117 117),(R (R Z5798 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2937 57),Z7060,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5275 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z6358 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R Z7251 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4704,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R Z1547 u90 90),(R Z5522 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2441 127),Z6749,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3596,(R Z7586 u24 24),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z5023 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨(R Z2660 u123 123),(R Z6891 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3833⟩⟩,⟨⟨⟨Z87,(R Z4239 u117 117),Z87,Z87⟩,⟨Z1030,(R Z5170 u84 84),Z1030,Z1030⟩,⟨Z1962,(R Z5858 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z7095,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4523,Z334,Z334⟩,⟨Z1235,(R (R Z5330 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6498 u24 24),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z4919 u84 84),Z625,Z625⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R Z5547 u106 106) u117 117),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2503 u108 108),Z6786,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3645,(R Z7641 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5063 u84 84) u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1815 u107 107),Z5687,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2681,Z6918,Z2681,Z2681⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4286 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1095,(R Z5202 u90 90),Z1095,Z1095⟩,⟨(R u7 Z1993 7),(R Z6057 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7135 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4568 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1375 91),(R Z5356 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6562 u28 28),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3458,(R (R Z7434 u24 24) u28 28),Z3458,Z3458⟩⟩,⟨⟨Z663,(R Z4945 u90 90),Z663,Z663⟩,⟨Z1656,(R Z5588 u106 106),Z1656,Z1656⟩,⟨Z2570,(R Z6830 u24 24),Z2570,Z2570⟩,⟨Z3725,(R Z7752 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5083 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z5719 u107 107),Z1831,Z1831⟩,⟨Z2743,(R Z6948 u24 24),Z2743,Z2743⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5130 u84 84),Z882,Z882⟩,⟨Z1867,(R Z5769 u106 106),Z1867,Z1867⟩,⟨(R Z2851 u63 63),Z7041,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z291,Z4396,Z291,Z291⟩,⟨Z1126,(R Z5254 u117 117),Z1126,Z1126⟩,⟨Z2052,Z6226,Z2052,Z2052⟩,⟨(R u127 Z3247 127),(R Z7204 u24 24),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4655,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,(R Z5391 u90 90),Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6733,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,(R Z7520 u24 24),Z3533,Z3533⟩⟩,⟨⟨Z701,(R Z5003 u107 107),Z701,Z701⟩,⟨Z1729,(R Z5623 u107 107),Z1729,Z1729⟩,⟨Z2632,Z6867,Z2632,Z2632⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z954 91),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1924,(R Z5805 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7069,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4473 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5283 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6374,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z7273,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4905 u84 84) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5526,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u44 Z2459 44),(R Z6753 u24 24),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3613,(R Z7592 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),Z5029,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1763 u106 106),(R Z5666 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2665 u123 123),Z6895,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7101,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4539 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5338 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2250 44),(R Z6513 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3390,Z7325,Z3390,Z3390⟩⟩,⟨⟨Z631,(R Z4927 u106 106),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5553 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7690 u24 24) u28 28),Z3663,Z3663⟩⟩,⟨⟨Z798,(R Z5067 u84 84),Z798,Z798⟩,⟨Z1819,(R Z5694 u117 117),Z1819,Z1819⟩,⟨Z2694,Z6924,Z2694,Z2694⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5227,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u71 Z2007 71),Z6095,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7147,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4584 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5364 u90 90) u107 107),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2316 u46 46),Z6622,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3498,(R Z7442 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4950 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R Z6834 u24 24),Z2586,Z2586⟩,⟨Z3739,Z7777,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5106 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1835 44),Z5730,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4168 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5138 u84 84) u106 106),Z909,Z909⟩,⟨Z1871,(R Z5777 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2884 56),Z7046,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z295,(R Z4408 u117 117),Z295,Z295⟩,⟨(R u7 Z1141 7),(R Z5264 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6275,Z2067,Z2067⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7222,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4667,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5401 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u106 106),(R Z6737 u24 24),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z5013 u106 106),Z705,Z705⟩,⟨Z1736,Z5636,Z1736,Z1736⟩,⟨Z2643,Z6876,Z2643,Z2643⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5159 u84 84) u107 107),Z973,Z973⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7074,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5288 u117 117),Z1210,Z1210⟩,⟨(R Z2161 u46 46),Z6422,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,Z7293,Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4910 u84 84),Z599,Z599⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5533 u107 107),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2482,Z6757,Z2482,Z2482⟩,⟨Z3618,Z7605,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),Z5045,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5673 u107 107),Z1787,Z1787⟩,⟨Z2670,Z6900,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5194 u90 90),Z1054,Z1054⟩,⟨Z1975,Z6002,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7121 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5343 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2254 44),(R Z6525 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3443,(R Z7332 u24 24),Z3443,Z3443⟩⟩,⟨⟨Z646,(R Z4933 u117 117),Z646,Z646⟩,⟨Z1637,Z5560,Z1637,Z1637⟩,⟨(R u57 Z2522 57),(R Z6808 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,(R Z7705 u24 24),Z3677,Z3677⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5075 u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u44 Z1823 44),(R Z5703 u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6930,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5235,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z6110,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7175,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4600 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5374 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2323,Z6710,Z2323,Z2323⟩,⟨Z3505,(R Z7490 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4981 u106 106),Z680,Z680⟩,⟨(R u65 Z1695 65),Z5606,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,(R Z6841 u28 28),Z2598,Z2598⟩,⟨Z3759,Z7803,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),(R Z5113 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,Z5741,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6971 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨Z1854,(R (R Z5756 u106 106) u107 107),Z1854,Z1854⟩,⟨(R u126 Z2815 126),Z7007,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z265,Z4379,Z265,Z265⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z6127 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R Z7191 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,Z4627,Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5380 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z6720 u24 24),Z2339,Z2339⟩,⟨Z3515,(R Z7501 u24 24),Z3515,Z3515⟩⟩,⟨⟨Z689,(R Z4993 u107 107),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5612 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6856,Z2610,Z2610⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R Z4182 u84 84),Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1898,(R Z5791 u107 107),Z1898,Z1898⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z7054,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4432 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5271 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z6310 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7243 u24 24),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4688,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R Z5512 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2430 127),Z6742,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3591,(R Z7581 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z5019 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4235,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5166 u84 84),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1954,Z5845,Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z7084 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4514 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),Z5301,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2243 44),Z6470,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3376,Z7302,Z3376,Z3376⟩⟩,⟨⟨Z618,(R Z4915 u84 84),Z618,Z618⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5543 u106 106),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2500,Z6773,Z2500,Z2500⟩,⟨Z3635,(R Z7636 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z770 12),(R Z5060 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1794,Z5681,Z1794,Z1794⟩,⟨(R u56 Z2677 56),Z6909,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4279 u90 90) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R (R Z5199 u90 90) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),Z6039,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7131 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4564 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1370 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u44 Z2259 44),(R Z6542 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3454,(R Z7412 u24 24),Z3454,Z3454⟩⟩,⟨⟨Z653,(R (R Z4942 u90 90) u106 106),Z653,Z653⟩,⟨Z1649,Z5575,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z6818 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7725 u24 24),Z3708,Z3708⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5080 u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1828,(R (R Z5713 u106 106) u117 117),Z1828,Z1828⟩,⟨Z2735,Z6938,Z2735,Z2735⟩,(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4150 u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,(R Z5127 u84 84),Z878,Z878⟩,⟨Z1863,(R (R Z5764 u106 106) u117 117),Z1863,Z1863⟩,⟨(R u56 Z2826 56),Z7038,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z287,(R Z4387 u107 107),Z287,Z287⟩,⟨Z1123,Z5250,Z1123,Z1123⟩,⟨(R u56 Z2044 56),Z6178,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3208 126),Z7197,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4644,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1484,(R (R Z5385 u90 90) u107 107),Z1484,Z1484⟩,⟨(R Z2346 u125 125),Z6726,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,(R Z7515 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z695,Z4997,Z695,Z695⟩,⟨Z1723,(R Z5619 u107 107),Z1723,Z1723⟩,⟨Z2619,Z6861,Z2619,Z2619⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4191 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u27 27),(R (R Z5150 u84 84) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1921 u117 117),(R Z5800 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2938 57),Z7061,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5277 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z6359 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z551 12),(R Z4715 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,(R Z5523 u107 107),Z1553,Z1553⟩,⟨(R u127 Z2443 127),Z6750,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3606,(R Z7589 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z733 71),(R Z5024 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),(R (R Z5663 u106 106) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2661 u123 123),Z6892,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5172 u84 84),Z1032,Z1032⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z7096 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4531,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5331 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2247 44),(R Z6502 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3385,(R Z7321 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z626,(R Z4921 u90 90),Z626,Z626⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5549 u106 106),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2504,Z6788,Z2504,Z2504⟩,⟨Z3647,(R Z7646 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z787,(R (R Z5064 u84 84) u107 107),Z787,Z787⟩,⟨(R Z1816 u107 107),(R Z5689 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2683 56),Z6919,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4288 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5203 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1995 7),(R Z6058 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7136 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z386,(R Z4571 u106 106),Z386,Z386⟩,⟨(R u91 Z1381 91),(R Z5357 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2263 44),Z6577,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3488,(R Z7436 u24 24),Z3488,Z3488⟩⟩,⟨⟨(R Z673 u30 30),(R Z4946 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1658,(R Z5589 u107 107),Z1658,Z1658⟩,⟨Z2576,(R Z6831 u24 24),Z2576,Z2576⟩,⟨Z3733,(R Z7761 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5086 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1832 44),(R Z5720 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2744,Z6953,Z2744,Z2744⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4156 u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R Z5132 u84 84),Z885,Z885⟩,⟨(R Z1868 u108 108),(R (R Z5770 u106 106) u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2868 127),(R Z7042 u24 24),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z292,Z4399,Z292,Z292⟩,⟨Z1127,Z5256,Z1127,Z1127⟩,⟨Z2057,Z6247,Z2057,Z2057⟩,⟨(R u127 Z3257 127),Z7210,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4656,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5392 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2388 126),Z6734,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z7539,Z3534,Z3534⟩⟩,⟨⟨Z702,Z5006,Z702,Z702⟩,⟨Z1731,Z5625,Z1731,Z1731⟩,⟨Z2634,Z6868,Z2634,Z2634⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z958 91),(R (R Z5155 u84 84) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1925,(R (R Z5807 u107 107) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z7070,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4475 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6382,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z7276,Z3333,Z3333⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z4907 u84 84),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5527,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z5032 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u106 106),(R (R Z5668 u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z6896,Z2666,Z2666⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨Z1972,(R Z5986 u24 24),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7107 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4545,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5340 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6514 u24 24),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3424,Z7326,Z3424,Z3424⟩⟩,⟨⟨Z632,Z4930,Z632,Z632⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5554 u107 107),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6801,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R (R Z7692 u24 24) u28 28),Z3670,Z3670⟩⟩,⟨⟨Z799,(R (R Z5069 u84 84) u117 117),Z799,Z799⟩,⟨(R u44 Z1820 44),Z5696,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2695,Z6925,Z2695,Z2695⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z5229,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2010 71),Z6102,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7153,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5365 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2318 u46 46),Z6642,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3500,(R Z7446 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4975 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5594 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,(R Z6836 u24 24),Z2589,Z2589⟩,⟨Z3741,Z7798,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),(R Z5107 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1836 44),Z5732,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 Z2780 62),Z6962,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4170 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5139 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5781 u106 106),Z1879,Z1879⟩,⟨(R (R u56 Z2899 56) u64 64),Z7047,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z296,Z4414,Z296,Z296⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z6294,Z2069,Z2069⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7227 u24 24),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z5406 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3568,Z7566,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z5014 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,(R Z5648 u117 117),Z1738,Z1738⟩,⟨Z2645,Z6884,Z2645,Z2645⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R (R Z5160 u84 84) u107 107),Z974,Z974⟩,⟨(R Z1945 u46 46),(R Z5824 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2946 57),Z7075,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4490,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5290,Z1222,Z1222⟩,⟨(R u44 Z2194 44),Z6442,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3353,Z7295,Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R Z4911 u84 84) u106 106),Z602,Z602⟩,⟨(R u127 Z1588 127),Z5536,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2484,Z6759,Z2484,Z2484⟩,⟨Z3619,Z7613,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5674 u107 107),Z1788,Z1788⟩,⟨(R u56 Z2671 56),Z6902,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R (R Z4274 u90 90) u106 106),Z141,Z141⟩,⟨Z1070,(R Z5195 u90 90),Z1070,Z1070⟩,⟨Z1976,Z6018,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7123 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4554 u106 106) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5344 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6526 u24 24),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨Z1638,(R Z5562 u117 117),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3679,(R Z7706 u24 24),Z3679,Z3679⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5076 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1824,(R (R Z5708 u106 106) u107 107),Z1824,Z1824⟩,⟨(R (R Z2715 u84 84) u120 120),Z6931,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5237 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6111,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),(R Z7177 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4603 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5375 u90 90) u106 106),Z1447,Z1447⟩,⟨Z2325,Z6713,Z2325,Z2325⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z681,(R Z4982 u107 107),Z681,Z681⟩,⟨(R u65 Z1698 65),(R (R Z5608 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z6843 u28 28),Z2602,Z2602⟩,⟨Z3761,Z7810,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z853 65),(R Z5116 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R Z5748 u117 117),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6972 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4128 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z865,(R Z5121 u84 84),Z865,Z865⟩,⟨Z1856,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1856,Z1856⟩,⟨(R u126 Z2816 126),Z7016,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,(R Z4382 u106 106),Z267,Z267⟩,⟨Z1118,Z5247,Z1118,Z1118⟩,⟨Z2030,(R Z6130 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3205 126),(R Z7192 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,Z4631,Z450,Z450⟩,⟨(R Z1471 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u125 125),Z6723,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,(R (R Z7512 u24 24) u28 28),Z3519,Z3519⟩⟩,⟨⟨Z690,Z4994,Z690,Z690⟩,⟨Z1706,(R Z5615 u106 106),Z1706,Z1706⟩,⟨Z2611,Z6857,Z2611,Z2611⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4183 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5146 u84 84),Z917,Z917⟩,⟨Z1902,(R Z5794 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2935 57),Z7055,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4435 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5272 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),Z6342,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7246 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4695 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1542 126),Z5519,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2435 127),Z6743,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3593,(R Z7582 u24 24),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z5021 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z5657,Z1751,Z1751⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5167 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1957,(R Z5848 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7085 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4515 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5308 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2244 44),(R (R Z6494 u24 24) u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3380,Z7307,Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z4916 u84 84),Z620,Z620⟩,⟨(R u127 Z1594 127),(R Z5544 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2501 u108 108),(R Z6782 u24 24),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3642,(R Z7637 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z771 12),(R Z5061 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1813 u107 107),(R Z5683 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2678 56),Z6911,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4280 u90 90) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,(R Z5200 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7132 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4566 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1372 91),(R (R Z5354 u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6550 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3455,(R Z7413 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z654,(R (R Z4943 u90 90) u107 107),Z654,Z654⟩,⟨Z1654,(R Z5582 u117 117),Z1654,Z1654⟩,⟨(R Z2556 u117 117),Z6822,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,(R Z7741 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z811,(R (R Z5081 u84 84) u90 90),Z811,Z811⟩,⟨(R u44 Z1829 44),(R Z5715 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2740,Z6939,Z2740,Z2740⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4151 u84 84) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5128 u84 84) u106 106),Z879,Z879⟩,⟨(R Z1865 u108 108),(R Z5766 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2828 56),Z7039,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z288,(R Z4388 u107 107),Z288,Z288⟩,⟨Z1124,Z5252,Z1124,Z1124⟩,⟨(R u56 Z2046 56),(R Z6190 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3209 126),Z7200,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨Z1485,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6731,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,(R Z7516 u24 24),Z3530,Z3530⟩⟩,⟨⟨Z699,Z5000,Z699,Z699⟩,⟨Z1724,(R Z5620 u107 107),Z1724,Z1724⟩,⟨Z2620,Z6864,Z2620,Z2620⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u27 27),(R (R Z5151 u84 84) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1922 u117 117),(R Z5802 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4463,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6362 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,Z7266,Z3321,Z3321⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z4716 u117 117),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1555,Z5524,Z1555,Z1555⟩,⟨(R Z2449 u107 107),Z6751,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,(R Z7590 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5025 u107 107) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2663 u123 123),Z6893,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R (R Z5174 u84 84) u117 117),Z1038,Z1038⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7097 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4535,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5332 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2248 44),(R Z6506 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3386,(R Z7322 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z628,Z4924,Z628,Z628⟩,⟨Z1606,(R Z5551 u107 107),Z1606,Z1606⟩,⟨(R Z2505 u108 108),Z6793,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3649,(R Z7650 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z788,(R Z5065 u84 84),Z788,Z788⟩,⟨(R Z1817 u107 107),Z5691,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2684 56),Z6920,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z4054⟩⟩,⟨⟨⟨Z194,(R Z4291 u90 90),Z194,Z194⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5206 u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u7 Z1996 7),(R Z6059 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7145,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z387,(R (R Z4575 u106 106) u117 117),Z387,Z387⟩,⟨(R u91 Z1384 91),(R Z5361 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,Z6578,Z2295,Z2295⟩,⟨Z3489,(R Z7437 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R Z674 u46 46),(R Z4947 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z6832 u24 24),Z2581,Z2581⟩,⟨Z3737,Z7769,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z825 1),(R Z5103 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1833 44),(R (R Z5721 u107 107) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2772,Z6959,Z2772,Z2772⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5134 u84 84) u117 117),Z887,Z887⟩,⟨(R Z1869 u108 108),(R Z5772 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2869 127),(R Z7043 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z293,Z4403,Z293,Z293⟩,⟨Z1128,Z5260,Z1128,Z1128⟩,⟨Z2058,Z6269,Z2058,Z2058⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7216 u24 24),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4659 u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R Z5395 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2390 126),Z6735,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7541,Z3563,Z3563⟩⟩,⟨⟨Z703,Z5010,Z703,Z703⟩,⟨Z1734,(R Z5628 u117 117),Z1734,Z1734⟩,⟨Z2640,Z6869,Z2640,Z2640⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4214 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z961 91),(R (R Z5157 u84 84) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,(R Z5809 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2943 57),(R Z7071 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6394,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z4908 u84 84),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u91 Z1580 91),(R Z5528 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2472 44),Z6755,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨(R u56 Z2667 56),Z6898,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨Z1973,(R Z5990 u28 28),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7118 u24 24) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4546,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5341 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6515 u24 24),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3425,Z7327,Z3425,Z3425⟩⟩,⟨⟨Z635,Z4931,Z635,Z635⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5555 u107 107) u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,(R (R Z7695 u24 24) u28 28),Z3674,Z3674⟩⟩,⟨⟨Z800,(R Z5071 u84 84),Z800,Z800⟩,⟨Z1821,(R Z5698 u117 117),Z1821,Z1821⟩,⟨Z2700,Z6926,Z2700,Z2700⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4305 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5231 u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u71 Z2012 71),Z6106,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7158,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4596 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5371 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2319 u46 46),Z6646,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3501,(R Z7451 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4977,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R Z6837 u24 24),Z2590,Z2590⟩,⟨Z3754,Z7800,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R Z5108 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6964,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4171 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5140 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5784 u106 106) u117 117),Z1885,Z1885⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z7048,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z297,Z4415,Z297,Z297⟩,⟨(R u7 Z1145 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6305 u24 24),Z2071,Z2071⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7238 u24 24) u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u12 Z494 12),Z4675,(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u126 Z1530 126),(R (R Z5413 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z6739,Z2402,Z2402⟩,⟨Z3569,(R Z7567 u24 24),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z5015 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z5653 u106 106),Z1739,Z1739⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4223,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z5161 u84 84) u107 107) u117 117),Z980,Z980⟩,⟨(R Z1948 u46 46),Z5826,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2947 57),Z7076,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4492,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5292,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2196 44),Z6446,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3357,(R Z7296 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z605,(R (R Z4912 u84 84) u107 107),Z605,Z605⟩,⟨(R u127 Z1589 127),(R Z5538 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2488,Z6761,Z2488,Z2488⟩,⟨Z3620,Z7625,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R Z5052 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,(R Z5675 u107 107),Z1789,Z1789⟩,⟨(R u56 Z2672 56),Z6905,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4275 u90 90) u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1072 u117 117),(R Z5196 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7127 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4555 u106 106) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2256 44),(R Z6527 u24 24),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩,⟨⟨Z649,(R Z4939 u90 90),Z649,Z649⟩,⟨Z1640,Z5564,Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7713 u24 24),Z3690,Z3690⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5077 u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1825,(R Z5709 u106 106),Z1825,Z1825⟩,⟨(R (R Z2717 u84 84) u120 120),Z6932,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4372,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5238 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z7178 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5376 u90 90) u106 106),Z1461,Z1461⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3509,Z7494,Z3509,Z3509⟩⟩,⟨⟨Z684,Z4989,Z684,Z684⟩,⟨(R u65 Z1700 65),(R Z5609 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,(R Z6845 u28 28),Z2605,Z2605⟩,⟨Z3763,Z7818,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5117 u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,(R (R Z5753 u106 106) u107 107),Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z6976,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4142 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R (R Z5123 u84 84) u117 117),Z875,Z875⟩,⟨Z1857,(R (R Z5759 u106 106) u107 107),Z1857,Z1857⟩,⟨(R u126 Z2818 126),Z7017,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,(R Z4383 u106 106),Z269,Z269⟩,⟨Z1119,(R Z5248 u106 106),Z1119,Z1119⟩,⟨(R u56 Z2033 56),Z6162,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3206 126),Z7193,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4635 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1472 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u125 125),Z6724,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,(R Z7513 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z692,Z4995,Z692,Z692⟩,⟨Z1712,(R Z5617 u107 107),Z1712,Z1712⟩,⟨Z2612,Z6858,Z2612,Z2612⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4184 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1919,(R Z5797 u107 107),Z1919,Z1919⟩,⟨(R u57 Z2936 57),Z7056,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4436 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5273 u106 106) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z6357 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3303 126),(R Z7250 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4703,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1546 126),Z5521,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2437 127),Z6745,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3595,(R Z7583 u24 24),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z5022 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5659 u117 117),Z1754,Z1754⟩,⟨Z2658,(R Z6890 u24 24),Z2658,Z2658⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4238 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5168 u84 84) u117 117),Z1023,Z1023⟩,⟨Z1961,Z5855,Z1961,Z1961⟩,⟨(R u121 Z2961 121),Z7093,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4520 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5328 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2245 44),(R (R Z6495 u24 24) u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3382,(R Z7309 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z621,(R (R Z4917 u84 84) u117 117),Z621,Z621⟩,⟨(R u127 Z1595 127),(R Z5545 u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2502 u108 108),(R Z6783 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3644,(R Z7638 u24 24),Z3644,Z3644⟩⟩,⟨⟨Z774,(R Z5062 u84 84),Z774,Z774⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u56 Z2679 56),Z6912,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4283 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z5201 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6049,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,(R Z7134 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z369 71),(R Z4567 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1373 91),(R Z5355 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6551 u28 28),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3456,Z7418,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4944 u90 90),Z657,Z657⟩,⟨Z1655,Z5587,Z1655,Z1655⟩,⟨Z2560,(R (R Z6829 u24 24) u28 28),Z2560,Z2560⟩,⟨Z3719,(R Z7749 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5082 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R Z5718 u107 107),Z1830,Z1830⟩,⟨Z2741,Z6941,Z2741,Z2741⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4152 u84 84) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z881,(R (R Z5129 u84 84) u107 107),Z881,Z881⟩,⟨(R Z1866 u108 108),(R Z5768 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2832 56),Z7040,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z290,Z4391,Z290,Z290⟩,⟨Z1125,Z5253,Z1125,Z1125⟩,⟨(R u56 Z2047 56),(R Z6194 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7202,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z460,Z4651,Z460,Z460⟩,⟨Z1487,(R (R Z5388 u90 90) u107 107),Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z6732,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,(R Z7517 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z700,(R Z5002 u106 106),Z700,Z700⟩,⟨Z1726,(R (R Z5621 u107 107) u117 117),Z1726,Z1726⟩,⟨Z2623,Z6866,Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R (R Z5152 u84 84) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1923 u117 117),(R (R Z5803 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z7068,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5280 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6370,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R Z4904 u84 84),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1556,Z5525,Z1556,Z1556⟩,⟨Z2454,Z6752,Z2454,Z2454⟩,⟨Z3610,(R Z7591 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R Z5027 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u106 106),(R Z5665 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2664 u123 123),Z6894,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5176 u84 84),Z1041,Z1041⟩,⟨Z1969,Z5970,Z1969,Z1969⟩,⟨Z2965,Z7100,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z338 7),Z4536,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5336 u90 90) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6510 u24 24),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3388,Z7324,Z3388,Z3388⟩⟩,⟨⟨Z629,Z4926,Z629,Z629⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5552 u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),(R Z6795 u24 24),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3651,(R (R Z7689 u24 24) u28 28),Z3651,Z3651⟩⟩,⟨⟨Z794,(R Z5066 u84 84),Z794,Z794⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R u56 Z2685 56),(R Z6921 u24 24),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u24 24),(R Z5225 u106 106),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3123 u108 108),Z7146,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5363 u90 90) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2310,Z6602,Z2310,Z2310⟩,⟨Z3495,(R Z7439 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4948 u90 90) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R Z6833 u24 24),Z2582,Z2582⟩,⟨Z3738,Z7771,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5105 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5723 u107 107),Z1834,Z1834⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6960 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5136 u84 84),Z897,Z897⟩,⟨(R Z1870 u108 108),(R (R Z5775 u106 106) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7044,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R Z4407 u117 117),Z294,Z294⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨Z2061,Z6271,Z2061,Z2061⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7217 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4666,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R Z5397 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2394 126),Z6736,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z7547,Z3564,Z3564⟩⟩,⟨⟨Z704,(R (R Z5012 u106 106) u107 107),Z704,Z704⟩,⟨Z1735,Z5630,Z1735,Z1735⟩,⟨Z2642,Z6875,Z2642,Z2642⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5158 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R (R Z5812 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2944 57),(R Z7072 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4480 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5287,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),(R Z6406 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3351,Z7285,Z3351,Z3351⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z4909 u84 84),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u127 Z1583 127),Z5530,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6756,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5672 u107 107),Z1773,Z1773⟩,⟨Z2668,Z6899,Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z5188 u84 84) u117 117),Z1051,Z1051⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7119 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5342 u90 90) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2253 44),(R Z6522 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3427,Z7331,Z3427,Z3427⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨Z1633,(R Z5557 u107 107),Z1633,Z1633⟩,⟨(R u57 Z2521 57),(R Z6807 u24 24),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,(R Z7703 u24 24),Z3675,Z3675⟩⟩,⟨⟨Z804,(R (R Z5074 u84 84) u90 90),Z804,Z804⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨Z2706,Z6927,Z2706,Z2706⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6107,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z3181 62),Z7173,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4598 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2320 u46 46),Z6650,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3503,Z7489,Z3503,Z3503⟩⟩,⟨⟨Z679,Z4979,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5599 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6840 u28 28),Z2596,Z2596⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5111 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1838 44),(R Z5739 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6965,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4174 u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z5141 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R Z5789 u107 107),Z1893,Z1893⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7052,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z298,Z4416,Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5269 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z6306 u24 24),Z2074,Z2074⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7240 u24 24),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4679 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1535 126),Z5509,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u63 63),Z6740,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z5016 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R Z5654 u107 107),Z1741,Z1741⟩,⟨Z2649,Z6886,Z2649,Z2649⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R (R Z5163 u84 84) u107 107),Z986,Z986⟩,⟨(R Z1949 u46 46),(R Z5833 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2948 57),Z7077,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4498 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5296,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2198 44),(R Z6450 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4913 u84 84),Z609,Z609⟩,⟨(R u91 Z1590 91),Z5540,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2489,Z6764,Z2489,Z2489⟩,⟨Z3632,(R (R Z7633 u24 24) u28 28),Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R Z5057 u84 84) u90 90),Z758,Z758⟩,⟨Z1791,(R (R Z5676 u107 107) u117 117),Z1791,Z1791⟩,⟨(R u56 Z2673 56),(R Z6906 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4276 u90 90) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1073 u117 117),(R Z5197 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7129 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4559 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1368 91),(R Z5350 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6530 u24 24),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3449,(R Z7400 u24 24),Z3449,Z3449⟩⟩,⟨⟨Z651,(R Z4940 u90 90),Z651,Z651⟩,⟨Z1643,Z5566,Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7715 u24 24),Z3691,Z3691⟩⟩,⟨⟨Z808,(R (R (R Z5078 u84 84) u90 90) u106 106),Z808,Z808⟩,⟨(R u44 Z1826 44),(R Z5710 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6934,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4072⟩⟩,⟨⟨⟨Z247,Z4375,Z247,Z247⟩,⟨Z1113,Z5240,Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6118,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z7189,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4615 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R (R Z5377 u90 90) u106 106),Z1464,Z1464⟩,⟨Z2334,Z6716,Z2334,Z2334⟩,⟨Z3510,Z7495,Z3510,Z3510⟩⟩,⟨⟨Z686,Z4991,Z686,Z686⟩,⟨(R u65 Z1701 65),(R Z5610 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6848,Z2607,Z2607⟩,⟨Z3764,Z7824,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5118 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,(R (R Z5754 u106 106) u107 107),Z1850,Z1850⟩,⟨(R u62 Z2790 62),(R (R Z6982 u24 24) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4123 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26309 ok26309)
