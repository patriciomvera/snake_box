import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s16268 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7674755343157132083220) (lf 548869) (lf 548869)) (lf 16644571321) (lf 6510338129) (lf 3309935)) (node (lf 3288473609) (lf 97926681115943860034904068) (lf 8121032805) (lf 1785946)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 16712130791) (lf 139651667968076)) (node (lf 129204361732267) (lf 123159329734856) (lf 3457321) (lf 7674584199774221926408))) (node (node (node (lf 1409392645) (lf 828753601907441700) (lf 1409392645) (lf 1409392645)) (lf 4362592315) (lf 15504007363) (lf 3506557)) (node (lf 5704458261) (lf 8412670172896167501956) (lf 131407411962027) (lf 116559775957036)) (node (lf 2886000675) (lf 42336231399437) (lf 25502367852) (lf 136354475212896)) (node (lf 97318390292645) (lf 16577716423) (lf 3424567) (lf 7453367386077380771848))) (node (node (node (lf 1140924421) (lf 999900283486847014) (lf 1140924421) (lf 1140924421)) (lf 35738356162593) (lf 127558718603428) (lf 7822320290746845429784)) (node (lf 1677893641) (lf 40136939708425) (lf 13503516619794991923246) (lf 128655343566906)) (node (lf 125905692565667) (lf 5436465227) (lf 3449251) (lf 6051162634893771505672)) (node (lf 4228243495) (lf 1549304248956157976) (lf 3227975) (lf 8191020978444014092300))) (node (node (node (lf 112161729912964) (lf 1071971072872398928) (lf 112161729912964) (lf 112161729912964)) (lf 13624713411) (lf 135805324288167) (lf 125356808634426)) (node (lf 119857371898002) (lf 128106595147973) (lf 1666398940256026706) (lf 125357748158536)) (node (lf 7046750245) (lf 16040714443) (lf 3293455) (lf 6051225685288554807304)) (node (lf 4362477585) (lf 1843405) (lf 3211609) (lf 6493992585651732906004)))) (node (node (node (node (lf 1204357) (lf 8560036932408750424090) (lf 1204357) (lf 1204357)) (lf 1531963) (lf 15101321425) (lf 3252619)) (node (lf 5436219409) (lf 125907840344261) (lf 128108608659657) (lf 136354475212896)) (node (lf 1318945) (lf 129206375243971) (lf 2023655) (lf 9371972926716181774420)) (node (lf 129205167022243) (lf 1794259) (lf 3260715) (lf 7305658325498614562824))) (node (node (node (lf 4630683653) (lf 7305703376888051138596) (lf 4630683653) (lf 4630683653)) (lf 106115691405471) (lf 1876069) (lf 3441023)) (node (lf 83572884127876) (lf 1468229558850879559) (lf 130857655943338) (lf 128654404042796)) (node (lf 15235063971) (lf 114912724082885) (lf 14093884496544902529086) (lf 9150639028225121796196)) (node (lf 96768634470564) (lf 6510256201) (lf 3350935) (lf 5682263784414951669772))) (node (node (node (lf 10201669764) (lf 7305793449980110340134) (lf 10201669764) (lf 10201669764)) (lf 106115691389089) (lf 57731273482311) (lf 112160387203096)) (node (lf 12416393365) (lf 7047028807) (lf 140203773485263) (lf 126456722931776)) (node (lf 1026915284114751620) (lf 5302214727) (lf 3211529) (lf 7231754255613330292744)) (node (lf 11879702695) (lf 12765696389844703002698) (lf 3195211) (lf 7231844329804901122060))) (node (node (lf 385055) (lf 14161600707) (lf 9076870068535266394278) (lf 136352327729216)) (node (lf 2214846491) (lf 128106595147913) (lf 1859795) (lf 136352864600136)) (node (lf 3288637449) (lf 1712209) (lf 3227925) (lf 6125039683181291503624)) (node (lf 12886352046) (lf 12913153249393756454942) (lf 3359067) (lf 7674584206371291693076)))) (node (node (node (node (lf 1597587) (lf 7231862355198526914592) (lf 1597587) (lf 1597587)) (lf 105015911276699) (lf 123709957996704) (lf 3539321)) (node (lf 12013707411) (lf 125908377247941) (lf 136355080093924) (lf 1884262)) (node (lf 87046201075363972919787536) (lf 981897982156300482) (lf 16712122552) (lf 9150612001129799385178)) (node (lf 1053944578930204834) (lf 5704933397) (lf 3375413) (lf 828759097586614280))) (node (node (node (lf 13221568645) (lf 828755801064947750) (lf 13221568645) (lf 13221568645)) (lf 140200551866543) (lf 13134550210374361710628) (lf 116558433779736)) (node (lf 116558434312324) (lf 13893181639) (lf 7315742765) (lf 8412670162993851039802)) (node (lf 12013887651) (lf 112713566560397) (lf 140204243271902) (lf 128658296356966)) (node (lf 1433647) (lf 5704851481) (lf 3522881) (lf 6272559594774731063308))) (node (node (node (lf 13423018121) (lf 7305793455477668479024) (lf 13423018121) (lf 13423018121)) (lf 106115624272032) (lf 57731273252903) (lf 123155503644696)) (node (lf 88520954912905) (lf 44535120437257) (lf 1144045712696983758) (lf 112163608428616)) (node (lf 843815) (lf 7449731143) (lf 3178765) (lf 6051198663690790535176)) (node (lf 12819226795) (lf 122610245066907) (lf 3178833) (lf 828753600296828940))) (node (node (lf 1695903) (lf 8338874188302428700867) (lf 9076870067985174806694) (lf 123158724870216)) (node (lf 6375596059) (lf 128107132035209) (lf 2023543) (lf 123158993305676)) (node (lf 1333122667527847972) (lf 12396644407632502292496) (lf 3244315) (lf 7453205256490795139080)) (node (lf 102266595197074) (lf 17114603743) (lf 3318163) (lf 828753600833699860)))) (node (node (node (node (lf 872488965) (lf 7231871362397781671968) (lf 872488965) (lf 872488965)) (lf 104466155389082) (lf 15772459235) (lf 3391869)) (node (lf 1728659) (lf 7822338331541218279556) (lf 1925227) (lf 2080894)) (node (lf 1008911880453079192) (lf 1053962173398212802) (lf 1007723) (lf 9150612004428334268512)) (node (lf 26941055131661) (lf 117112082825364) (lf 3506485) (lf 882806691161735176))) (node (node (node (lf 11074183301) (lf 882806693175001126) (lf 11074183301) (lf 11074183301)) (lf 1144019871287689374) (lf 128108474425509) (lf 136349643374616)) (node (lf 10604445842) (lf 1646665) (lf 1957999) (lf 9150611983537613340730)) (node (lf 368677) (lf 14027432077) (lf 3195139) (lf 139653681234026)) (node (lf 7449485359) (lf 8120967193) (lf 3227973) (lf 7231790286609372577804))) (node (node (node (lf 9887797121270329483268) (lf 1044942878038360132) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4765294659) (lf 128108608643239) (lf 116559775957036)) (node (lf 1270064574955216914) (lf 5436416009) (lf 1144045712428351662) (lf 119860189937736)) (node (lf 15436464295) (lf 14966989007) (lf 3162383) (lf 7231790284410349322248)) (node (lf 16040583343) (lf 1843419) (lf 3293521) (lf 6051225691885624573972))) (node (node (lf 2214731789) (lf 55531042086981) (lf 7047274597) (lf 125358016593996)) (node (lf 12819112095) (lf 1044949476249747592) (lf 8523800679) (lf 126457528238156)) (node (lf 10994520702001000833058) (lf 1008921229322191048) (lf 3211553) (lf 7010501413119470108680)) (node (lf 170432221659174) (lf 17114587343) (lf 3457381) (lf 7674593213570546450452))))) (node (node (node (node (node (lf 548883) (lf 6125057707475405668378) (lf 548883) (lf 548883)) (lf 16644513944) (lf 6510338081) (lf 3342703)) (node (lf 5435957257) (lf 117111478853827) (lf 7047258185) (lf 136354072559706)) (node (lf 1564831) (lf 12175328513094859710530) (lf 2040055) (lf 123159530176596)) (node (lf 102815948431523) (lf 6107603027) (lf 3162411) (lf 828753600028393480))) (node (node (node (lf 2483134469) (lf 7305658340891777351716) (lf 2483134469) (lf 2483134469)) (lf 8523358271) (lf 15504007331) (lf 3539325)) (node (lf 10182981044251920580612) (lf 1630279) (lf 131407411765419) (lf 123156845821996)) (node (lf 11208532131) (lf 44535388872717) (lf 2089087) (lf 139653010145376)) (node (lf 97318390292621) (lf 1827015) (lf 3522871) (lf 7674728314962298044424))) (node (node (node (lf 1677860873) (lf 1044936279760633894) (lf 1677860873) (lf 1677860873)) (lf 175926223028272) (lf 125909249589412) (lf 8265042148516679974936)) (node (lf 2214797321) (lf 5436416071) (lf 13503584176538181550126) (lf 9372062984415078187066)) (node (lf 125905692565637) (lf 5436465223) (lf 3547567) (lf 6124949611188743929864)) (node (lf 7449468967) (lf 12691900407449651839000) (lf 3260743) (lf 8559955859918876213260))) (node (node (node (lf 13691617421) (lf 7674737355146901635140) (lf 13691617421) (lf 13691617421)) (lf 14161584323) (lf 128108608413863) (lf 1523770)) (node (lf 119859250970779) (lf 110514274869385) (lf 2023651) (lf 9150611991234194735176)) (node (lf 3288653833) (lf 14966972615) (lf 3326223) (lf 6125012661583527231496)) (node (lf 106114751783085) (lf 1745101) (lf 3227993) (lf 7010501419716539875348)))) (node (node (node (node (lf 1335429) (lf 6125057710773940551712) (lf 1335429) (lf 1335429)) (lf 34638576050203) (lf 15101321377) (lf 3408249)) (node (lf 1204243) (lf 125908377215173) (lf 136904835915977) (lf 126459138850916)) (node (lf 53330676293657) (lf 129207314784459) (lf 2039929) (lf 126458065109076)) (node (lf 837765199746654370) (lf 1728707) (lf 3309867) (lf 7453232278088559411208))) (node (node (node (lf 9463472261) (lf 7674638258362913259556) (lf 9463472261) (lf 9463472261)) (lf 140200686117051) (lf 57731139018789) (lf 3539327)) (node (lf 954846693886673028) (lf 1468229558850871362) (lf 129207784521898) (lf 105565599039546)) (node (lf 11476983971) (lf 14027432139) (lf 14093884496544902398014) (lf 136354743648356)) (node (lf 96768634470540) (lf 8120967253) (lf 3375425) (lf 5903624713299868942348))) (node (node (node (lf 109961364447364) (lf 7674728331454972461094) (lf 109961364447364) (lf 109961364447364)) (lf 106115691323553) (lf 61029942616135) (lf 8265096191712208519192)) (node (lf 10805780617) (lf 4899528713) (lf 140203773485231) (lf 128655746220096)) (node (lf 125355399856260) (lf 6375989323) (lf 3227913) (lf 7453115184498247565320)) (node (lf 12819243183) (lf 14967070923) (lf 3244363) (lf 7453205258689818394636))) (node (node (lf 647215) (lf 15235342531) (lf 8781695141208057757862) (lf 112163608428616)) (node (lf 4228128799) (lf 128107132035269) (lf 1859763) (lf 139651399532616)) (node (lf 7046832165) (lf 53331750395977) (lf 3326229) (lf 6493974564656153624584)) (node (lf 12886352044) (lf 105785658228184424664121374) (lf 3162463) (lf 8191093040436098662420)))) (node (node (node (node (lf 1597603) (lf 7674584212968361459744) (lf 1597603) (lf 1597603)) (lf 105015911211163) (lf 6913040483) (lf 3187075)) (node (lf 14161191059) (lf 125907840311429) (lf 128108541542600) (lf 1917034)) (node (lf 106113677910169) (lf 1053955576194228418) (lf 136905708339384) (lf 128657491050586)) (node (lf 1053944579064422562) (lf 5704818709) (lf 3391797) (lf 7010555456314998652936))) (node (node (node (lf 10000375941) (lf 828759099599880230) (lf 10000375941) (lf 10000375941)) (lf 140200551866527) (lf 13134568224772871192612) (lf 125354526933016)) (node (lf 1253523) (lf 15503794375) (lf 7315693645) (lf 8634058113476532584506)) (node (lf 15235113123) (lf 13758980237) (lf 140204243271870) (lf 136354877866086)) (node (lf 3288719403) (lf 8120868889) (lf 3547567) (lf 6493920523659648335884))) (node (node (node (lf 1155085) (lf 909831590682116158) (lf 1155085) (lf 1155085)) (lf 106115624206496) (lf 61029808136231) (lf 9150593950447406153752)) (node (lf 101715631349897) (lf 7047028805) (lf 1144045712696983726) (lf 8265096218100487585864)) (node (lf 127005338427555) (lf 7449862223) (lf 3195149) (lf 6124985639985762959368)) (node (lf 16040452267) (lf 122610245001371) (lf 3211601) (lf 882806691430170636))) (node (node (lf 1695919) (lf 1613893) (lf 1908841) (lf 1638472)) (node (lf 6375858207) (lf 1044949476249747652) (lf 8523817079) (lf 9150593979034708475980)) (node (lf 1333122666856742920) (lf 12396644407632502259728) (lf 3277083) (lf 6272631650169745866760)) (node (lf 2523172) (lf 140202833862863) (lf 3342687) (lf 7010510426915794632724)))) (node (node (node (node (lf 1409359877) (lf 7453232291282698944544) (lf 1409359877) (lf 1409359877)) (lf 102816283967642) (lf 15369789635) (lf 3416479)) (node (lf 12013756563) (lf 8412634141899923931268) (lf 61030076604459) (lf 105564659515436)) (node (lf 123158188531864) (lf 1679437) (lf 1007707) (lf 9371972933313251541088)) (node (lf 24741897609229) (lf 14967005383) (lf 3522869) (lf 936849886690279432))) (node (node (node (lf 13221666949) (lf 891813892429758502) (lf 13221666949) (lf 13221666949)) (lf 1144019871287591070) (lf 125909316706469) (lf 139648178307096)) (node (lf 1253401) (lf 44535120453701) (lf 69826438324327) (lf 9371972912422530613306)) (node (lf 6778363941) (lf 13758931085) (lf 3227907) (lf 139654620758136)) (node (lf 3154468903) (lf 8120770585) (lf 3342661) (lf 7305577262904345001996))) (node (node (node (lf 112711552835717) (lf 1071965575314260038) (lf 112711552835717) (lf 112711552835717)) (lf 5033730115) (lf 131407277777095) (lf 125355869110316)) (node (lf 10404369013426501148690) (lf 57729796874249) (lf 1007735) (lf 123158724870216)) (node (lf 126455515504802) (lf 16040730831) (lf 3211535) (lf 7453151213295266594824)) (node (lf 1450033) (lf 1794261) (lf 3342673) (lf 6051252713483388846100))) (node (node (lf 3288473613) (lf 97926090784102505085681668) (lf 66527500755017) (lf 1671244)) (node (lf 14966595743) (lf 1044949476249731208) (lf 1040503) (lf 128656551526476)) (node (lf 10994736874783114616866) (lf 114912791199944) (lf 3244321) (lf 7231862342004387381256)) (node (lf 20804714534) (lf 17114587295) (lf 3539303) (lf 8191102047635353419796))))) (node (node (node (node (node (lf 548899) (lf 6493992588950267789338) (lf 548899) (lf 548899)) (lf 136352328261784) (lf 53332689952801) (lf 3482023)) (node (lf 3288604689) (lf 125907571876035) (lf 8121032777) (lf 125359358771296)) (node (lf 1826975) (lf 12175328519692063703115) (lf 17114783975) (lf 9150593983432754987092)) (node (lf 129204227498147) (lf 1745107) (lf 3195179) (lf 7010510420318724866056))) (node (node (node (lf 4630618117) (lf 7674611236765148987428) (lf 4630618117) (lf 4630618117)) (lf 8523341883) (lf 15772442819) (lf 3359103)) (node (lf 117108257235091) (lf 1468216364308684866) (lf 130857656139978) (lf 125355869110316)) (node (lf 11476967587) (lf 59928820162573) (lf 69826438225983) (lf 126459138850916)) (node (lf 95119232770189) (lf 2023647) (lf 3359035) (lf 7674737322161552801800))) (node (node (node (lf 4899151881) (lf 1071957877524906022) (lf 4899151881) (lf 4899151881)) (lf 175926223028256) (lf 127558718357668) (lf 9150485864056349065240)) (node (lf 10805780629) (lf 57729796874311) (lf 140203773485287) (lf 116561118134336)) (node (lf 94569074278532) (lf 6376005711) (lf 3383707) (lf 6272523563778688778248)) (node (lf 7449600047) (lf 1794139) (lf 3293511) (lf 8781316788803793485836))) (node (node (lf 253969) (lf 15235326147) (lf 131407143526599) (lf 125357211287616)) (node (lf 981886983952621714) (lf 128107132035271) (lf 2023635) (lf 126457259802696)) (node (lf 7046832167) (lf 16040714439) (lf 3178773) (lf 6493947543058389352456)) (node (lf 105564995961004) (lf 123159933780172) (lf 3277145) (lf 7231862348601457147924)))) (node (node (node (node (lf 1597573) (lf 6493992592248802672672) (lf 1597573) (lf 1597573)) (lf 1414197357364863018) (lf 123710025113761) (lf 3424633)) (node (lf 1812111379) (lf 117111478853765) (lf 136904835899593) (lf 1867876)) (node (lf 10625612834976808763408) (lf 129206509461699) (lf 206716307161192) (lf 128657088397396)) (node (lf 1053937981860438178) (lf 1728659) (lf 3326251) (lf 7674593206973476683784))) (node (node (node (lf 10000343173) (lf 1044936279626416164) (lf 10000343173) (lf 10000343173)) (lf 140200686117039) (lf 13134568226422340206660) (lf 94568200896536)) (node (lf 116558434312338) (lf 113812943986883) (lf 7315742821) (lf 9150449853951027707962)) (node (lf 12013854883) (lf 114912724082829) (lf 140204310388927) (lf 139653278580836)) (node (lf 95119165653132) (lf 6510256153) (lf 3408193) (lf 6051198665889813790732))) (node (node (node (lf 13422895236) (lf 8781695105466144456742) (lf 13422895236) (lf 13422895236)) (lf 106115288670369) (lf 61029942616103) (lf 116558433779736)) (node (lf 12416458905) (lf 5436416069) (lf 140203773452495) (lf 139650862661696)) (node (lf 1026915284114751620) (lf 7449731147) (lf 3260681) (lf 7674476113383164837896)) (node (lf 16040468655) (lf 14698504347) (lf 3342667) (lf 7674566187574735667212))) (node (node (lf 1216014783430770704) (lf 14161633475) (lf 9076843046387410583718) (lf 116561655005256)) (node (lf 6375612447) (lf 114912455598217) (lf 1728691) (lf 116561923440716)) (node (lf 7046733833) (lf 101553310987325458780586000) (lf 3162395) (lf 828750301493461000)) (node (lf 12550824099) (lf 12913288357932668928030) (lf 3211615) (lf 8781388850795878055956)))) (node (node (node (node (lf 106663500726404) (lf 6494001599448057430048) (lf 106663500726404) (lf 106663500726404)) (lf 104466155454634) (lf 7181475939) (lf 3219847)) (node (lf 1269907) (lf 125908377182341) (lf 136355080093896) (lf 136355146301546)) (node (lf 105563922088088) (lf 1053962173398221003) (lf 16712007864) (lf 9371999951612480929882)) (node (lf 1417261) (lf 1531270608053633044) (lf 3424565) (lf 7231916385199915925512))) (node (node (node (lf 11074117765) (lf 7305703377987562766374) (lf 11074117765) (lf 11074117765)) (lf 864796144299262110) (lf 13134568226422339960868) (lf 126454038577176)) (node (lf 1302681) (lf 15503777987) (lf 7315693613) (lf 123157785346106)) (node (lf 1351717) (lf 14027432133) (lf 140204243140798) (lf 139653412798566)) (node (lf 3288719399) (lf 8120967241) (lf 3178821) (lf 828743704692031500))) (node (node (node (lf 1206988890464952324) (lf 909834889216999492) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 106115221553312) (lf 108203214755541699262988326) (lf 125354526933016)) (node (lf 828750302635262088) (lf 4899512329) (lf 1076488969238724782) (lf 116561655005256)) (node (lf 11678310562) (lf 14027448523) (lf 3244301) (lf 6493920521460625080328)) (node (lf 12819226791) (lf 120410684874907) (lf 3244369) (lf 909828289194442764))) (node (node (lf 13825851550) (lf 55530505183301) (lf 66527500755045) (lf 139651399532616)) (node (lf 10805829787) (lf 936859236700815496) (lf 8121147495) (lf 125358016593996)) (node (lf 1333122667527831560) (lf 114912858317001) (lf 3326235) (lf 6493992579054663139336)) (node (lf 2523156) (lf 140202833862815) (lf 3514795) (lf 7231871355800711905300)))) (node (node (node (node (lf 2483101701) (lf 1044936279357980704) (lf 2483101701) (lf 2483101701)) (lf 855786745484361882) (lf 15369789603) (lf 3441021)) (node (lf 14161240211) (lf 8412670170696942895236) (lf 109412288176133265261609002) (lf 109962706092076)) (node (lf 2617548835) (lf 44535388921925) (lf 1007675) (lf 126458870415456)) (node (lf 26941055082509) (lf 1827027) (lf 3359031) (lf 1044936277747367944))) (node (node (node (lf 13221798021) (lf 909828290939273254) (lf 13221798021) (lf 13221798021)) (lf 1144019321196232862) (lf 128108474179749) (lf 8486340027006813945880)) (node (lf 18143619751945) (lf 4899528773) (lf 69826438291535) (lf 126456320278586)) (node (lf 827429) (lf 936861435992506508) (lf 3252619) (lf 101166210834470)) (node (lf 4228243499) (lf 1549291054011318296) (lf 3162439) (lf 7453151215494289850380))) (node (node (node (lf 11543879812) (lf 936859785516154954) (lf 11543879812) (lf 11543879812)) (lf 5033746499) (lf 131407277777063) (lf 126455380754476)) (node (lf 120409073868947) (lf 7047028745) (lf 974947) (lf 9150593976835685220424)) (node (lf 3288653861) (lf 13893198023) (lf 3244303) (lf 7674512142180183867400)) (node (lf 4362477615) (lf 1794253) (lf 3490133) (lf 6125039689778361270292))) (node (node (lf 5435957261) (lf 97926681079912863791333380) (lf 8121032807) (lf 125358553464916)) (node (lf 1302683) (lf 1663051) (lf 974951) (lf 9150639015030982262860)) (node (lf 10994736881380318601250) (lf 123159329751244) (lf 3277089) (lf 7305649318299359805448)) (node (lf 136902151184537) (lf 9371954918371161129118) (lf 3457387) (lf 7453367392674450538516))))) (node (node (node (node (node (lf 1161964990027153412) (lf 828753601236353050) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 136352328261784) (lf 6510223393) (lf 3359091)) (node (lf 5436088337) (lf 125908377182403) (lf 136904835916005) (lf 1835104)) (node (lf 14966841503) (lf 12175328519692063694914) (lf 2089207) (lf 125358553464916)) (node (lf 129205167038635) (lf 14295916739) (lf 3244331) (lf 7231871349203642138632))) (node (node (node (lf 2483200005) (lf 828759099465662500) (lf 2483200005) (lf 2483200005)) (lf 106115691405487) (lf 15772442787) (lf 3383707)) (node (lf 117108257235077) (lf 12027736546106405347394) (lf 130857656139946) (lf 126455380754476)) (node (lf 12013838499) (lf 12249124497688531386436) (lf 14093884496544902529118) (lf 128658162139236)) (node (lf 97318390243469) (lf 135254830104774) (lf 3391803) (lf 7674755336560062316552))) (node (node (node (lf 9740205143287027277828) (lf 8560145025396877279270) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 106115691389105) (lf 1892455) (lf 8265060162915189489688)) (node (lf 10268876937) (lf 44535120453641) (lf 131407411994799) (lf 125357211287616)) (node (lf 125355869642914) (lf 7449747535) (lf 3178761) (lf 6493884492663606050824)) (node (lf 11879702699) (lf 52232909840411) (lf 3342663) (lf 6125039685380314759180))) (node (node (lf 647185) (lf 13624729795) (lf 9076870068535266394310) (lf 1572928)) (node (lf 1302559) (lf 114912455614601) (lf 2023603) (lf 128656283091016)) (node (lf 7046750217) (lf 16040845519) (lf 3195157) (lf 6051252706886319079432)) (node (lf 11879694508) (lf 69825498701915) (lf 3342681) (lf 7305649324896429572116)))) (node (node (node (node (lf 1335443) (lf 828752502127362080) (lf 1335443) (lf 1335443)) (lf 105015911276715) (lf 15101206689) (lf 3449251)) (node (lf 1220755) (lf 125907571875973) (lf 1117020816129425608) (lf 136354743648356)) (node (lf 10625756950164884619280) (lf 129207314800843) (lf 16712122600) (lf 136353669906516)) (node (lf 1053944579064430763) (lf 1744981) (lf 3457325) (lf 6494019600652427411464))) (node (node (node (lf 11074084997) (lf 7305793448880598712356) (lf 11074084997) (lf 11074084997)) (lf 140200686117023) (lf 13134568226422340206628) (lf 109961363914776)) (node (lf 116558232961156) (lf 13490512067) (lf 7315742797) (lf 109963645616186)) (node (lf 15235080355) (lf 13758980293) (lf 140203773386943) (lf 9372063007504822370404)) (node (lf 96768634421388) (lf 8120868937) (lf 3440961) (lf 6124985642184786214924))) (node (node (node (lf 109961364447364) (lf 1044936280431722544) (lf 109961364447364) (lf 109961364447364)) (lf 106115624272048) (lf 65427989127239) (lf 9150539907251877609496)) (node (lf 12416393353) (lf 57729796874309) (lf 140203773452463) (lf 9372062987713613070400)) (node (lf 125355869642884) (lf 6375989319) (lf 3326217) (lf 5903624711100845686792)) (node (lf 11745452199) (lf 122610245066955) (lf 3490125) (lf 7674584201973245181964))) (node (node (lf 1433759) (lf 15235375299) (lf 9076870068535266164902) (lf 119860189937736)) (node (lf 4228112411) (lf 128106595131529) (lf 135255098540210) (lf 8412724216084984234060)) (node (lf 7046832137) (lf 12396576851988690042896) (lf 3195163) (lf 7305631303900850290696)) (node (lf 12550824083) (lf 12913288357382577569822) (lf 3277151) (lf 6494001592850987663380)))) (node (node (node (node (lf 1089541) (lf 828753601639006240) (lf 1089541) (lf 1089541)) (lf 104466155454618) (lf 15504023779) (lf 3375485)) (node (lf 1466515) (lf 8412670172896167502018) (lf 136355080077512) (lf 2031736)) (node (lf 123156108132504) (lf 1053962173263995074) (lf 1040507) (lf 125359358771296)) (node (lf 26941055131685) (lf 14295802005) (lf 3473717) (lf 7305703361494888349704))) (node (node (node (lf 13221601413) (lf 855785095410728998) (lf 13221601413) (lf 13221601413)) (lf 1144019871287689390) (lf 128108474425541) (lf 1245208)) (node (lf 1302675) (lf 1035941177416278210) (lf 7315497005) (lf 125356808634426)) (node (lf 303139) (lf 114912724033677) (lf 1148553160883421374) (lf 136355146301546)) (node (lf 4228259887) (lf 6510157849) (lf 3195205) (lf 7010429357724455305228))) (node (node (node (lf 1207006482650996740) (lf 936856486981271620) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1597507) (lf 128108608643271) (lf 136349643374616)) (node (lf 1270046982769172498) (lf 57729259970569) (lf 1144045712696787118) (lf 9150539933640156676168)) (node (lf 15436406946) (lf 14027448519) (lf 3326221) (lf 7010429355525432049672)) (node (lf 16040452263) (lf 999919527894007962) (lf 3260753) (lf 936849886958714892))) (node (node (lf 1140957193) (lf 55531042054213) (lf 57731273498697) (lf 123158993305676)) (node (lf 1319071) (lf 1044945627757707400) (lf 991351) (lf 9150611993433217990732)) (node (lf 1400875) (lf 123709085556937) (lf 3178785) (lf 828752500516749320)) (node (lf 20669825044) (lf 17114587355) (lf 3424613) (lf 7305658332095684329492)))) (node (node (node (node (lf 4630585349) (lf 6494001601647080685604) (lf 4630585349) (lf 4630585349)) (lf 1564735) (lf 15772475619) (lf 3473789)) (node (lf 1220629) (lf 8412670172895966150788) (lf 131407411962059) (lf 112161729380396)) (node (lf 2885984291) (lf 44535388921869) (lf 1007725) (lf 128657893703776)) (node (lf 11068532859376786243596) (lf 1728711) (lf 3408183) (lf 7305793433487435923464))) (node (node (node (lf 1122313) (lf 936849888703545382) (lf 1122313) (lf 1122313)) (lf 1581121) (lf 127558718603460) (lf 102264782405656)) (node (lf 2214797333) (lf 57729259987013) (lf 69826438291503) (lf 9371981919621785370682)) (node (lf 6778363941) (lf 1695823) (lf 3350935) (lf 5460866824533992112136)) (node (lf 7449468971) (lf 1549304248150851608) (lf 3211591) (lf 7674512144379207122956))) (node (node (node (lf 13691363460) (lf 1044949475108126800) (lf 13691363460) (lf 13691363460)) (lf 13356277955) (lf 135805324288199) (lf 1409068)) (node (lf 102265185853586) (lf 114912455614661) (lf 811091) (lf 8486529204579442917448)) (node (lf 2617548809) (lf 14966972619) (lf 3260687) (lf 8191020976244990836744)) (node (lf 4362477613) (lf 1843413) (lf 3178841) (lf 6125057704176870785044))) (node (node (lf 2214731785) (lf 97926681115941660810297348) (lf 66527500738633) (lf 1736788)) (node (lf 12819095707) (lf 58829979623499) (lf 17114800375) (lf 136353133035596)) (node (lf 102816082665643) (lf 123159329751240) (lf 3408169) (lf 7453223270889304653832)) (node (lf 12886417560) (lf 1843297) (lf 3285391) (lf 7674728321559367811092))))))
set_option maxRecDepth 524288 in
private def p16268 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf461e8809c9317112c26049898a0e14ca4c3c055129e043a43cc03110f1261607e80c90171016603e8025064601624c1c0fb130124ee213893a9303073403a497f80de02e2134c26b04d213ba4bec24d023125ee1ab82b68c1f00cc30741e58396092c0f2438387060f2208ac89f0295034e069811492f30b8415b4977868a15624bac50707e214d24b9c04711eb23d402b496f81ee25ba4b8c105017125be12680cd022925b606788c1001201224b5c419087d25a608181cb048e08d24b3c1cd03c9259601583e100bd258e0df88d292c3072c12581e892bf041c11a495d848e256e0e581e892b308a403a49578396041c4944887820e221a4aac40706d9254e22382b692a3043c02b894f8aa615e2002c0050549221e0ec8886929b1064255494b887213ba4a4c32300ad251e1f1829a8b5b07cc2c985ad0485247e203810e922b22340a5490f86ae0de2480c013053522fe2ac88be90df1564487462783b21362311c3930145186e30d82348c4322340a6461f86ca21ba30dc1d90a6118660ec835b0c2b040c03a4119819a103c08c46138a0e14c22fbc5d106d914be29781d9047510ce2fb84328c1f0ce402f4265866e0182124c24903fd098e132826309dd182611a823703b2181628383f10a61180e06888c88473145c11c46018692247a2ffc083122917d61a2890087df0d4c1f745138072144a2d5c5170b55127628c849c8793146c1e445278a2e149a106c51d041914a628b85288b43183c2d045e38c361862003c609000d16ce30485e28ad318242b445598c2615622d8c5b30b61166e2d9859a8bbb17d42ee45cf8bea173a2fec6050bf917e630285f889c3189c27045a98b52180a2f9c5a90be5179e2d485e68bb716a42ed45bb8b5216ea2f8c5f10c0117be2ff85ee8bcb17fc2f2457d8bfe15f229cc6150a7116de30a85b68a43188c290461d8c42148230cc6190a41181e30f85208a77187429044e18c0e1382003c53b000d14e629c800681af03a406b48b78a0222da4a2c5030a21250e06488fa928303dc06680b8927f03dc06288bc927b030c08740d7811a035a49dc425002924e620181108b1f18142c749378012017c1f08116926b03dc06580b8924f033c49948ef81ee032c493457381b605f447785728b9b16a42e64933805e0122492c02d124915b6309856c9263048c433492f81ee01d22afc013053d01b6036855f0bfe17bc1f4404b8062012a496c55f00d9220e017888292570ba4026492986b201d2493c0b900122372492c0c70091248e0e681e88b830904086455d80da157430485c1121924862de8546923f14fc488491d86360dea2e4c6150b91246e0e380749233072c11e4917839201d248ac2d106d9244e03981e68ac301b42ae86090b822332261c06d0ac217c430084c292230d0412e82c7054d243e2e8836e921b0b1c15445638ac601b21f7c52507dd242e04780ae921301bc0f3490789360c1a482c06f02a9240e2a585d48ab315640364901880a0dca47fc23f03d1162e2f8858a8b7318242dc48fd824a06aa47dc08f1181171e2d485c691f304940a2455b8ab601b243ac06d06e621d42ac48f780ee015402388f58a961552479c20b02f123c612688ea8b4f186c2d348ef8bfe1622476c5db0b52155a475c1c903d1235e0d388d691d3069c0f348e78a1a1484305861b0c3123962cb85818c0a1602471c1c90c2d2386279850c8c1b183c30648df8ac201b226bc35b09ad159e2b386150a912376065804891b70d6c03a48d981fe08f2460c103017116160bd806d118216122c1c6130b0522d62bd854b8c12152a2d2c6270b4921a60f988b50a19154e30a85528a57138429088690c0d08e611c852a91af00d402e48d58c2a161229fc5c700da14fc2b148d38aba01b2468c25900da0a9c2ae88cf8c121702466c45304ba0aaa465c02f10fd23260168048918f0d5403a48c58176012245cc06d1172151a461c5ff0ae515be30a856e8b7b184c2de453d8a7a170415248c18c2a156a45fc577021d095611e81cb04a922f604780b8917718542b3414f805601220a3c1470016053a45cc6130ab121b6019805c8c4b075430bc12302a9168e006801302891516018886c847318942a286170a4108de11c806f046d150e2a185a2825f04b409784ee916f122c28748b58c16164e30d85929167223400a45ab89f614aa2cec5ab0b2b189c2ce45418b2a09142a085ae916318943138590915f07d4447c521111e1652456c15103f122ae27f85328bd3189c2f448a9842e08640f6818c914f183c2ca48a58266074c0c648a389f6088c0fc48a18012004414c489f824e049410d489d842e086c092889b83a2063244cc22b042d21ce1338872912f0d741338318912b0314449c08f01511af623e86bc8a2702a4007814a88bf140c289445788ae117c2774891886a17de29085f7111f183c30e488d824e04a4277488b86be0c62444c5030a1d221e1b3807486e30d041b8488581ee032c08b488381a601222f5c6130bd52206062808f015521fe178804c90fb13fc288487b86b20dfa43cc2ef009921de1b685bd10eb184c2e8487386ba0c42205c0fb0816045a435c26110d521c61ab82df10df097c15b486d85da0132025c2ed009521ae1948355062121a63138616813b0274070486783ae05520adc12b039e056a432c15102e1) (q (ReplayFast.packedGroup 6 0x108628484ef0842108a55dc4eb08cd2ae61fc8530949f0ee4326427984f209dc36848b1949e181e45881f28bfb04f450b85fc893b074c45544158c0e105424e47138a36146438942ad855a09c21bac37500e92ade3d381f308e627c255ac1d7140d051621f803d02892ace24687a68daf0edc36b4ab183a62622557c38b14f50c561aa8314955b22ec2df4a498a062922454c22b11510c4e1af83129553105c55449f58a1227d2433c86708cd2aae15982f895530acc2334aa78a0e2a6a38ac00b00260a6236ec5190e29194e32986448d430eac1d783b30c8512c638684b10d41194e1d683b10db9193e0ef82428c8b194c32283a90c9d2a9654f821495472a7c10b4aa1870a29ea54fc1ed03de0052454c21709ce08ac4548219153b074c29944a1842a12842774a9b845614d254cc26106252a5e0f6841d09dd1aa635484af09621a7a54ac4b10d451c5628b851b0e291bee09c81f28d531bec25b86a8862f098418b4a6d870a29b2549c13f111d226e10d889b042d2a462758214951f00ec14d4a8d813e07d22d6c2230b5917162f885c489c313f427043d587aa13ba317c0a10c5d2a2e27f8530951304fc0f94a219442148238dc3ab0e352a1e01a805e950b12bc25686f6950704d40f94a8184ce0d741894a7f85e600c417c4a4b949614d253ec21501fe038253dc50709dd125e24b844494f3071c0c94a778716005253ac4fb044614a2137c26f063129ce28483a694e314142384a5f94be18a236dc3ab075e1b6a4f9c28913e529be07e809501c129b628183a694d716440f946e589761b92534c01503de0e342774a67801a052a532c2890885298e1498a618286110a52fc60d11c1297607a807494b7071c0f44a5989fe14d252bc1250295261e03c8986947b020c51e44a386c2128a519c34f146528560418a14927b01fc49e49d7868a275a108c1070421262e1a8898a8c03020c3004a25811a2892502c0f11409277e1a889de88ff11d423f494980fa252252ac1cb13a5294e010805491e706f447945f5810e17d2483c34d120d0fbe07983ee91ef006447b4a51825a055a504c341141128be0808a2e944f00845134a4f844616aa297c1070a5d261604a8984914b00ac02643d182020f42250c4a1114929361b381d300e9292e27382149493121c28740b188f204ec25a80b0948f07240ac4a45801e00240a54947801200444a34a438246055a520c419088128fe283838907ee0e9a44ec039015d1b8e371872709661bea371c4af095a1bd236fc21b0342227223dc6e308f61b7a51ec2d9080e0dca43fc02b10fd02ae016808f018e02aa51dc185035928ae09281488847108c00a4a0984b60c7418048d988b62842251c4a313b908d6178804e81cb03fc10981d1012a08d446c80e50712282428383a69047208c0b18a2a9473025446044d3827204f432d44678a12119a268c4d100e6134a51bc187035121d60db808910e928d61668323004a01f41a18259142616fc46785b70baa09ec1d6836c946703c429f8a128a7b09641a180590a7a1552518c03105de013a517c3d301c1253e03c894e866b0cd41bd4a2d865221ac1ed82989457057c4144a29824214e2513c07900ad289601080a2944715a42b84a218b3607da21ac9ef0869287e15e87968f4f13fc287474d8f4e0c843a64527882e110224bc497092a105c221446f8b2607da235c46f09c611aa279c4f30a4d287609e81f2943704fc25a84349433151c2de82a49333266402b4947928e0a724cac259132920d62a685e5077d208e41181691069285e4f781f28c5716dc13d45b1844616ac12185b10c55209e0b1815f104d28562a685c3058e0a9400080469427096415e82a48b9716e42e54a1186ca0ada507c331141b09841884a0b811a0362504c22b07ee0392503c12f02a928161e380da893f0d8424f826f062519f631980a10cf9280e2828530940300b402749ff8926143a4fec0f9137527ce20b89f293f710640c084a6850b0a141478014833f12d409d81df033d27e6418883d093621124fbc41713eb0acc23649f3891210fa4f8c42f13df17e42cb49ed87b2045a447c88f03e527ae30589e98b2607ca2fec415085d10b630385f9085912762fe849c93cf169c2cf49e58a8618424f1c03700c12786098813309dd25e612f8978919b0d3446649df88a60aa24eec31307ba0c624edc34b0ab127660e080f311a5275e20083ec93ab068c03049d381f201d24e8c0fb00e9273e0e381e6939b04940c5447f88fe1b9223dc47b08ea1b824e5c31f063a1ee24e4c25d06920b2c4c982a4938f140c0ff8510938b0d9429849c38032270618f8056937f126c18149bd839608d2311c0290c4526ee0e880748acf0b541c98567008d084604d821101ca0fdc11b45678ace028a4dcc03d087a052a0d9c1b3023e065c0bd49b786a2112c15342a186ba0a824dac8a70b5d02c6209842e815b02c400480ac9367123444442a184ce0ada14bc297001a0a824d8c28b135f0e141cc49ad8522110a4d5c187043526a620c84a4934f0a2c21f49a5883a106c00a49a3830e129a4d0c187042923660e8821311b1267e2838536933b00240a2494f821a253c02a499b806e017a4ccc5530b7d265e20f84a4932b007c16082a713272484023485185960b5442849918056017a4c7c0951269263607e809501bd) (ReplayFast.packedGroup 6 0x233c1618af08ee70a9c22887c28d87091c3da46b3849a1ed230bc52513ad14fe30b87ac874b097412d87bb0f720e76171878e858b05940ae81630f861eb439f82c511961efa162c45306a202240b1873f0f6a220c3d58b5b058608442ea426386522a6212bc0890493005c3da4235837202241a182c502de05940b5873f0f6a1ebc3d688830c4a1eac3db80eb046a26dc12b825d0ac621d443787bd0b52101418d898b0f821264189423582d61eb40b7873f0f6a220c3d581650f5e18943db80eb011206e41a1853e8423233c15440e58206039405c800905860b2c16487bf0e7e08d43e140e58f6a033c020c2cb0e7d005e00b87ab1282033404a87a901de09243db401781d203b407587a90f821edc1ce83a5002e2cd43d74017874603943d887bb1596033c39f82cb0176005c44387c4802f005c4ef80011325005e1a8845303860a9c0b1815f0b7e233c2e387b30f5a153c02088d30d6602ec0668995008e1eac3dc801701d203b407587a90f821edc04a83a5073a091c446821104c60052020c07f00821eac514808b12811ace56587a901d225bc3d546a18d421ab63e181610f5a249c3da46a18d5a0ba435087ba8d5b196402846a190f21ee40e1845306a2096447787ab0f6a25b406787b700a20ae417882a70ee61efa32cc0cf0f690aae229825906a20aaa327c2e111b1192e32789b50df5191628c86b28777191435686a107760ed4325412f87360e8409746538ca61b0a316c62d01421962359c51b0a3a1aca3ffc9cb0ffd20065b0880106421efa5b0c323063a1ef25afc20b02f92d7612c89b696b70d0c20382c306e502be01980ae96af0c745ab849b0ba617241814b59807602ba5abc31d160523b604182d906e6240c023436f91da0dba416c777105a210c0af879c8eef2d5c0b381610eed2d5e410816d0f05213e10d80ff04291b4e4ac884e86730ce43694a2189de083c255464187260af4320478f806201323bac32f07962c423a2c1351441065e3a287750e82065c3a347758332066c3ba47738b8e2ca23a2c7450ee606743c74b5587120f5a5a9c013002207c25a8c519095e178a2fec4ad0bf9108e240842281bb03745a7c1831549037600a80dd1545298614a8a60969b061c5a5c05f03592d261fb86128c4f0d843134b4787460bd25a2c4f710d12c365868046968716f42ef492192422bc25a0c32d06aa0dea513c553144d2cfe2de85b490ef0d0c43b8af0967b0cdc4cd499980fa2bc418f8998885b104c2164ae181062b821d9c3ab0766194223ac70708ea1c2a59dc687075619fa576c02915d9239620f84a691c304f4470479191ca1e4259cc41f098a129a59bc183043524060058900966b07545034423827a108a4c1c36713052cce28383fb0a692cc61b3835f132d11a628284c508d1172e1c4826c84fb096c18185cb04f92cbe112820c87ab0f5410d4b2d807602a2595c18704320854275809b145e12aa594c0eb010e158a593c4d109aa0d9c29a4b2583a6064a591cad90a692c7e58f8b2188fa12043924b1f8e5611e43994b1d89061caa58dc01d008d2c6600780a8962f006402a4b1593c2062a589c35f07a62832588c35f141922d606180e91169116622c84ee961b2c342a64b0f83821562586c5e507792c2e00c8046961301c41bd4a9986aa2a6253ac00914e92c0601e8015050e2c02583c56f0af129d6008829a8ceb004c0088a748ce316ec2ab466f8cea19c41f3866e923f021c48f4b05882e121c220412b8256073c0aa495595f2056404c897e8b8b0b0c4aa455f8b8a130226ec1d702b1108e43484dd0845053601e855f02992c0e1a0836e960300f40a64aff86be0c4257ec3e901b215bc2f64afb9546025400a46fd8e5212cc37e4af9825e055a57bc46312f12b3e00d808d00fe0364567804695eb0d3c5094af38686284a578c34904ba0a924b9c08d01d203620c7c2d5064225ca099c18f031604cc252493d880603b449e4aef812a28ba2b3c01b0acd2bb612c82bd15d70e4c13d4ae986aa0cb402f800d06212b9e20c84a695cb107c4d14a8d951a0e6245ac07f021a22d40234a919346061c5484a1586862852529c07914a52b8e01382c904b210ac1c9827e95c30b4400f804695bf078c03a4add87e2104256dc4ff0a62076452c44cf8a0a133c2994a178a66074c50b82190136038256cc22f045a01d256bc1af035a078c0c94ad58062013a569cacd03cd2b4620d8287087d2b3e2b785488d9f10740a084408d871b0c3674acd838e07342534949804a2522565c0fd012a02e24cec00f13392b261308014958f07440c94ac5893605ea136c26d062129de04c8a768a8315040f946c384421b0a329c2230ca52b0e00d8046904f097c00a46d78dae1ddc41388208f2304e40b84265806e0992382c071056d1b5e56187908da70d641bc46ad8d5a19041dc86d28d5b0ecc1d586428ca7089435646458ca6191436b8704958705a40ae8782909f1e74427816310851e4641988270f2129d60f882628127168431440918122024c277495992b220cc0b3879093d70e2c13848e193d62382303c60714e92b060a888a294bf025c277495982ca05bc3c144f394be13ca296c52d09dd089e1138958957f07342994abd92e20e9a23bc4770e652a760e5823a952708ac4ba4a1784622a7410a442f8a2e2a4a211ca17085d))) (q (q (ReplayFast.packedGroup 6 0x1cfc03f80430f56033431e417d80d605243d981c90f5e039404a87a900d2036c2ba855b120a1efc0e587b7038e1ec41058097043a12e40398011056e0e8c4cf82e50f821f0c292844d0d7d036e04a87a900d605243d981cb0f6e071c3d8820b03921ebc09080e500e601a4045801111aa15bc0be80db0932126c1e283190f7905260a487af031a1cfc0078097013205bc3e1815708c211620c6c0090cb105260048163058a059439f892b0f7503960358073012a1ea407480ef0f561edc4778a5503aa1cfc3d981630f5d01ae073807502921edc03587af012a1ea404b8069067e063407283050f760c1c3e2861906ce0d8415587be860f0b143d987b5043625a2182c06b0f5e063407287b102420cfc0a487b7012a1ea4034808b06c60d741b287c10f7a1f1407883c70936158c2b985cd0412241c1d2873f02c61ed44b487b285571f043de80f110dd06360a487b700d61ebc48282ab0f7e1f141ab818d0f75092646887aa831b0b142ae87b281cb092419f81490f6e01ac3d780950f5201a44968563118617340c687c501ca0d743dd82c50f661b0c0f440e5812a1ea4034833f00d61ebc49688c30ac617340c687c511a6233c0a487b70116003c3de83050326082450287c106c61eec229825d01ca0a9a182c7bd0f8a0cfc03485630b9a237c2f8849913520c141e387c106c61eec22984c0860b0cfc0088009060e0c1412e825b06361eec3dc829b05c60b8439f81670f85063619f808b001e0d941b383610f761f043de83c7140a09740c64149812a1ea404b80690116003c10f80ef02920aac1f588c307de0cfc1b2836706c2158c3dd87c10f7a17341e38a0504ba082c1ba830687df039c03a43eb82920aac04a87a901de01a4073892d067e01d2155c0e7120a01d41ad87be829302543d4806b0f5e039c3e28149120a01d43df835706b20d543dd87c10f7a0f1c1554375893206d43d842ab919a2a641f741498f8a02543d480ef00d61ebc03481490aea24b446985ef119e02cc1ba87bb0556277c3dc82b915aa01021bac0950f5203bc00880e707461f0429283ef13ae0f141e387bf0f7a25ec1ba8872829314243e280950f5203bc10f806b0f5e026404b806901160044004800f09de107c20b81b50f620874090820b07d623cc0be819509361ef42ba892d1186036c0a483c50f5a222c09d87c10a6e149435d457586a60d443e083a30f750fae034808b0b122354461855b01b60d441a683c50f76225c3de41b5842e064a0c6c307041225b2034c069036201ae007815480d306c407380750f5e07043db81b101ce01a411e81c30f8a0d843de83650f7609741b387c110ea1efc0dd87b1036a1ecc0e087b700d6022c008800904122a7c10987a9078e28142b88575119e17341838a0909321ee436f87ad023a001c00e873f10f20b0c3b9406983861f141b087bd06ca1eec12e83670f8221d43df81bb0f6206d43d981c10f6e01ac03481b10116003c29184c9031a064c0d0820904261eb43d4811d078e28142b88575000e17cc00e83eb0e7e1014356487583861f14073835b10e928e607880f30f521edc56280bb14712b1600f8a2988020d14476495b88020d1448285590ba217fc4ad831b10e60f1403649dd8a8e09242ac49b5838e26d24bec5d50be9256e48283690f7a20041a0836c925724ac3e148db839a236a49cc15d02ca1eb446587c291e309641a882bd088e0a9c2e3854f003e24343d588f10f5e234416287b291e309641a882bd088e0a9c2e3854f119e23c43d9808102d21eb431287b70256005c49387b091e30af400f890d11e21eaa486c07f0186011a468c0e712fa1ed2120c24101e61edc2aec6c312b509061a881bf11a2157422982408abb06fc1a889050ab9234648285630b8e2432261c2bb11a1128e0df8ac48483291c3d74161836201d2073c4a30f7e039c1a289dc81cf2d9425187bf120a03dc3d584c30f5e039c0e0892d0afa04143e0840504820584088424180de08fc12081e90f65058608281610f812416041808712091ab647787aa8947130c3d784a30e7e1ab4251873f05e201c41bf83e1161123fe05d805089472d945b087c309861ebc073806f0382041407b87c10f5601fc51484a30f6623fc59a857712712cd607389db0ab21ef41a9834f0f8a1eec172826711b1128e51480f70f5601fc08287c101ce090449c80f70f5601fc08287c109861ebc0e080e70af215dc46a8559166a0d3c3e284a30f752d9608187b696c727840c94b618986059c3d74b5f86520dea59ac35313bb04143e044a380d6130c3d7807106961ef413380fd0f52277425184990f6204845af4a33810a0204482c7ab11de1cfa261c06f0986055400586598cb20122261c06f02b224143e1873f01ce111c22e84630f8a1eec1a88103020a03dc3db87c10f560714292807f09852416482873e82c301bc05d8a290e7e0124005816102aa1eba0b0ca290e7e23bc3d580fd0f5202ec024802f0f5a070451981610f850fb657a83ed153317bc2e14a3381861cfc05d8a310f72014417482f10f761efc0438a329453030c07b87aa9397056c0d649b58342079a482c90502da048c3d6490d888e24324cac35f0f81264e47187ac93170d0412d830292df02ec05c496d8932064a0dbc0eb036e1562493c1bd11a521d60da81bb0f66246c3d8486f91a6) (ReplayFast.packedGroup 6 0xe6213fc393005209fa36fc6930d8712bc33d46bf8042270235dc34706e51ace44e8b5908851ab619d899a8d4305241b089a28d3f00d40a545f7884e061425340998682021c04c85f68ce320943e78199105510c6209813d086119662128427014d193e018829e8c7b032c07c89ec8143028431b461b8a66260c29a445d88ba1cea30bc18715cd180625a84b30d3d10c623c843086eb29041448494848b0dd412245f38202038a2f7c4f508fa14322f1c4890a4d171e1b08310875b1c841d6870e837b07040de88308b3b1c6c384458b89ce13b45b1458987f22712053c0a5014e0052261c0e9098502f607480bc8aeb021c5ad4573890223822b3c31d13150ce6204833888d3107c234456180ee2c2a29ec231142d0aee15d853c8abb08b4558453f828e23f40a5453785be243a26cc0391165130e03c810e895b066458b44a386aa2d7a247c3d311150afe15f8b5c88ff11fc16582c3057a1e8a23fc47f05aa0b343d2447f90c60b643cf41d583aa056223dc5a103f111de27e88ac88c7029c146839888c3105c4d6445d8e6612ec39b437f86b60dfa22cc4c5132d115e04b81f0885312dc2f14415895612940e984d884d32d4c13443ef811e2af21f4c15903aa0852105c831041620da1bac59d03f10d9e27b88e6854708ac1518a9a8633009413d867100ad04fe09f89e884f309e436a82750dd90c1e05f891e860b02fc31140bd817a2b3a162c45d09b90b0626685308547094412789830a65036e1a680da84fb1e8c18f87a084af186c29a40678b7e15241528067008d09261a5840307d109060468566846b00cc02f4211895606b41b08a0e80d301a424284770e5506ee09e81bb03ed075e0eb82110ed6057c40a421182d205743b441d7901a1d9c0b1880a839f00bc02741c9830e06b20e1c4ad082906ee4f784308343004400680a88143028433f416f86be27420b3c41f0832123a0a9c4e3134d05260c384aa825f0c2c2554121868a03cc2ac411983b2274a073c08712ed036e12d89be80d311ec23f86e88087134426c8361095501061aa8210802f005c02087af0492058c39f4041802e28cc124873f008606c40eb87c500821efc1a380690f7608d40b487c30f5a048c06d84471372095c26187b881b70924073873e80d3036c02087bf0086073c3d881d70f8a01cc124873f00d22bdc23187b9054209f43de40db84921cfc00b8043036201043df816f0f8604843dd811901b504862318375025e1f0206dc24900820a8c17a4041802e092439f804102de1f0a020c01701b61eec2318a430492010439f411984921cfc0b487ad024626e206dc2490e7e036c073c0171486010206dc04303ae1f1400b815304921cfc0b487ad0f6a26e447887b880d3092439f87c302de005a021c01704921cfc0b4853e808305a43d640178f66059c3e18041002e1ebc2318a46802f010c3df87b301ce036c00b83470341005e06d87b301ce06843d980690f6206ec02187bf120a005c2b185f301b60104073807503961edc1d186170f81005e3da80430f7e241400b40db80d21ec409081bb0f6a010c3df89050f660104039833f06ba0d943de87c5002e237c2c5830480d3092439f815f060d010e3d981670f8601041ab82e501c9010618c81670f861eec034804302921f1402080e505d61ee412c82490e7e0bac3dc801f05720d4415385c70a9e036a020c1c302ce1f0c02180690f76092439f80410f7a08443dc82c10f76059c3e18069008601043de82110f7209640a487c506a20c64124873f054e233c2ae811903d21edc3d581c700fe0722108c2eb16bd046602180e702321ed2020c7bb008605243e283510632097402082a70b7e23540f481eb038e06543d88121094501061248040838723ac3d740438f761efc1a182490e7e0b1c48280690632010c0e187b103d21ed40e587b7002e084449341c381ce246a021c06901ce245c3d787bb008606864c087c480870d0c124873f058e241418c804301ce070c0af87ad0f6a093412387ab0f6e03ac4da87b113ba249c46782a7000225bc02340698f7601cc0f48913067e0c64124873f07de1ebc35987ab00fe10a43df81a10f8a0d9c03487c1119e276436187b68343092439f81c302be1eb43da81a10f62005c1208601058910a6124873f0d661eac03f833f00e6039c0a4892906aa21d43e287c10f7a03b42b0406984921cfc0a4836100d21efa1f7c91307d704ac47181ac874b01cc0f4427d89360da41a6801f05a2200413e84290925036e48680da86eb0b843dc82b904921cfc51c895a86330c640a887ae8633111c523416784921cfc0b3816d13261eba024c03100910c1e3d989b50f590c160f3819509450b164ca87bc85570d844c042498f6a010c07380cf017104be0978156843b106422141c98f6203ac493418d84d6110a0a4c1490f660d6c073818d0f5e058c49c873e831b075c03a417d84be193a0a4c1cd06b60fba072c37b07c20dfa06dc6b30f55026607689da80d70cac1be406992221ef2021c06b00861f140eb87af001207343d981630cb21cfa021c0e500d6026404b806902921ecc0e487af01b6010c350873f02ce1f0c0be84570f7505f61a8855b120a01fc12487be8087036c03581490f6607243d780950f52072c3db81c70f62082c04b821d01ca01a42ba855b02fa1eec22986a10f6a)) (q (ReplayFast.packedGroup 6 0x1434305869d08521b42351c3df0f3a13dc286860b0b261bec35147b7965e1a62264c11309911ed60f481ae8f67061c10847af871a1eba0e4cb4d006e07223d7c09714f51b4636883b50de11e762398a41064d1d5e3f9875702be1f8a3cdc18504211e6656381c703691cae39584408f2f1ebc0f4472994ee0e9a37bc8230f1205743cb42ff8dee1c4417f87288f0f11cc2348b208e57299424a44c98996132403a470f89422c8a030c03500c11bf654286fc832727840c944cf845a133a37fc4c502562392373c505098a1bfc22c437586ea0872091c1570dce048a37fc3cb0a611a261aa837c8cd311cc4b583268abb15744e643cf8a0a107c3d083cf08b118a61c48a7a89cb12ac25284cb1399135e4b884d68953129c25484250621135e460853481ff038c07f81010a690bee26b82fa84771c5c25986f0821719a40858688842b0854427823a882b01c420a427189ca138c13845298dfe1caa23dc4fb0a5211ec31446ff89661bfa23ac4750e1d04ce15b8a11054201cc09946f5959623ec10b46578a0e132455c4309861212aa1d6c3ad0cad180630086a5096e1bd23a2c30912991cde32a82770c9918ee112863a8c6b054431a4415941a105239ac8010ffe1ff2389c75102ba1d4a328c07111790dae1b586508dcf04ac1628ae6858f0b1c3c146e58dca1b9a1b5c36b0c9111463c482bd0f0d1136389844d08a2216a389c83b08962112386c70d0f1a0b54425470d85b20b343c342c790760b1c41f40438086129a0cdc8210fa2066c418413b82761dea375c909022d0b6e00d8019002d044603f811085af0b54165885102d220ba167c2d70dd60b6c16787988dd71e7416888588dcb1b9437546db86d61bfa26ac1cd09a90b5e42f879b05ae215a36ac57f02e90ad636d82b50da90d9e1b38692872b137c1ca436786ce173e1f085cf07c619fa361c8a50f05146609a8b4486cf0c9c28c86c306cd1be628584948d9f13dc28c88e68913122436746bf835a29e40d746bb8dc60d9a250c3fb0941063e03b818e89eb01f435f408981121aea110c4f5044112b603b84ac8b8b021c2e2468589122aa22c5c4890f69054e2468152841f083c2c542118422129a30ec34116ad14f6037853c831f00940c744b581e22bf2217c4b5085d070e28c81c2849303b41244241818209020dbc085036d039e07680e687db0d3c1f645c586861712290c6650c66042c342438b8a120acc1c28abc856b142c39b423380220ad41c54231846608c403a44b1856614241c283ef135d12be4c483f915b1069e115874a80c3069c030442188fa1be21b4c3e30dc50c9e3df83270f621ef4239842106d21b3c233c5210cbe166c37d442187b21c4a1b4c9f30d9e1aa2193c32707c6119c3d883270516108425784730c3a0da2210c467064e1ec4239870c864f1c2c1d98467064e1ec423986cf08421c4c235c4b10272197a233cb21090211ac3d8871707721ecc32a4327864e0f7c19387c10f6211cc233828b07b60f8c38986a906d11c3620b89a68c3b0f6c3894327864e1ee459d4327864e0f8c3de87b1064e0ddc3dd44b189621c322e7c3ab0d0d12c644784b107562a52193c7bd064e1f0435487350f620a2c23989b1088a027c3a243698a42166c3db43278f822cec1b486a90e6a18742e788af0cfe19ec3498393064e0bfc1ec86808f8714842cd84d303e51f063d887bd08e61b3c3dfc47d0d211ef6240868c89af0ac41be44678a1611ac23387bd163d119e3d8846b07c61ebc28584d708ce2c7a3dec3e305820df2235c4810e0d119e159850908e6119c23584e9140d1c6e1ac835b0e351eee4f9870a8e1b1c341d5871e8f7325d430c86048f6f2a0c22246cf85661b3c20b88670f691ac61d586b088db00441c5c38b1579108623982b3071211b453f84208f6b14244fb47b388e60e14159846308da108605984208f5b1eb40d440e1820203823d8c4850ce51ce62c8859511451cc6573894d09920c42257c47d0e6212bc37c47358a2e146439c43b38766293c381471d88fa1cd2385c47d0e3a0eac38547af80e60df239bc3b50e6d10fe145843e8f5b2a1c0d5443f88e62b4421f84e9083a1bb2099c13309511eae4c68b548d3f06a434f81aa8e0f1c1c1d5871684730f9c11c47a989ee14323a6c1ab111a1a7a3a5cb270a65186e1c2842089430fe403a424b8496186a1e8c3d109420c7c18e87d28943215419187d484fb09f43a6831d06461d2a1e8c7d710ba0c8442b42c18a0e0fe416040e187a203840f784a0886327bc21846d9884a2aba270c13d08261384535419383262c940e885328d5f025c460426b8a2e1bac13585190dcd09ae36c83f70db21abc3d083890a0e28fc5a48535054228441358a208f4b10dc27747a3898a2b9236cc51b0db11e862628a028d5f1474357474989261e9a13ec27d0e911e7e12c827a8eab1fbc3aa815f0fc10a961a182a48ee70f1406c476b81da043a3b4ca1f0f291d9e20f84c514e11cfe0c4821a88db13ac27384ed08da2ad455d41d3894a12ac0e98b148b1707442c545ef891a143a091c41d02461102110c221115a27942f7473b805a0132370c73b09021214370473b963a1ba239bc7210db61c0a14ec29d07c6149c14d429d8a4e0a7238dc53104790f3e27783cf06be09b204cc4050131159e24d85668e13089435546ed814e) (ReplayFast.packedGroup 6 0x66043802d003215842a4854d0aa615f402b89c309860c6c3f040e7822e20e401d802501ce0446440881681cf20fc20080c7057224943c185f501da021c01685d50bae039c2a5857d0ac22c6c08887d103ba208446b8832822f20fc0168255108210041a289250f062b842a785db022e17fa12ac273018e24945a3411786360c8c1d640fb91d220b2068c73903e9031e024873b10721e0c062c2d50ce502be2b080af0fa1029e4cd87d0809300940478b58804b0d1c41f8025059a0e5c41c4025868e20fc024883b004a0e3c01683a31082100432183bd018a16cc4be881680930d1c41f8049080e24fc40b4049868e20fc1618025071e00b432183bd018e179450a8782804b0d1c02480a710760f8c15c883f071e00b411a87d1004a20e41778783142a17941de84070802205c42080fb018a045a012caf3004a0c8c12a40a787c60ae441f838f005a0ba4170878310720f6c00f8ae110e608d42a4883d07a216dc168404985720d1c41f838f005a210c02483e308be08d43e88481055e029c1cd85e50a9a15843c182e301a20f6c40b8407087e0bca1cdc02d077a0efc200842307362102240c0c705f10bce4c8887307a21bcc24086ee80930d1c1f182f305160124555845f163e210a024c34707c60124179c83f005a20e41ed82f310e620f418e8647080e100440b884101f6045a1d9cae1063a096c3158548868f0f8c1c08347076620f415c883904b60e3c016860f0fa20094190827b0b6a16ec2de854f15e2158441d82e70f050ece1f18688868f0f8c344834705da1e0c1f18537107620f4016804b075b08d43e8436f96860efa1a3c3e307010b4612d827a80970b2c12e834914321582016c7d7102e0b44016883f0fae205c1a3840d108202ec025883911fe0bc4173884310762bd42df85b70c0624cc3f88ae310410d1e3eb8885102d00b601680bb029e00b43eb8817068e1fc401980bb01ee22041ef811686c307341b0892e868f03043c1402d805a20e43eb881701760124168c783018219b2090c3b30a2a0eb202cc07d06de015a016c0bb005a0ae416880510f0500b63e8802d0fe61f5c40b83470f060c8c05d8121032a01642ab85db0bfe0ffc07b8116838f2b2c403412181761f5c40b8961106e0d1c3c1832300fa1bac2e985d10b92079c0d881c7039a15640908831108a03bc4208567100e2bbc41e46eb8bfe0ffc37547f3805a1e0c05d86d701821fc401c80a9011e1fc2016c7d1118a00bc01688210fe21fcc421842b064600943fe85b907260a023fec55512911fce05d805105d228d441d4347868e0d14422898310810c6619183188faf030c3eb87828fdf0c7c130883c8cdb24fc3f841b7836e19b23f1c34110791f864038b131079039e07385d08faf02fc49287f08fab28ac41847d385aa0b741658839108605f441d479d89fe2a2c4af85328cdb174451e462f826a1e722eec62f0cd908e656687ac844b13ec1128238872b17741ca47cf80fe22fa3d9c4110f4e1ecc43e84ff0f8b0e9c1c689408f6723644a2801112811d1615e8af50b8617941e0471587a62bfa313c00b163116ae23f8672844f10645318187134605243a28aa5153e189c1138714839310640c3821d0f6604bc0e4409389f607e404985aa83f716540fd47918df6077c3c847b98f721b1a3a3c7410e8e05743a147938286050400a461785b6011a22bc12708ad14b62778439148910c60d68a5b035d0e860ae8792861326ac2758148842b10c450e409d87ba106430b818714c60c245528a9f03b226ac4278215013a14b21cdc3a1073622323e0c90113711e561a0831d0bfd03e607c80fb14b11bde16b86f7057a1e5232ec1510cb91efe4de88aa8f7b072c45546f78dee20a226ec1d509ba22aa222c35b15150a4614884448f770f8c10847b983be1a923dbc6e90e43087435f405b8016050c149805b043a2b5a374c41d0282110a1ccc36508490c36446879e8087106402142ad861a0a0c156429b87c60a6c1cc4433882610ca36dc7210db61ba23cfc9e11695095659f879e84a3095412844d989b21e1e0098a6688d32ce40958468842b061c10a472384561aca38fc41f098a2ce4159812b14e1089e4d086a1044d1c560c38ae5098e0852240c4810e03146421146df8bde1a32368c2350d7d18761e288728bdf13dc24086d0884b26444cd82f486131094184415382a617ba2b9c25b0c39108e10884230ae6142c1938b1f0dfe1e1a2b9c6df0ae51b8e56f81a88dbf13dc368c50d0c161b3e09e89e88d67061c5958a4a8ae7084434644238d6615cc21184b30e011ace2b982110e5915ce10885730d191a8e37188e68d3b27bc50d4663870a1bb21e7c8230dee1df2147c0910d6509ae24a84408423084436f821104d61a4a142c3f7154d09ae3ce86ce842313dc10e8211051e10643ce850d0c16164c2d386fb0cbe07245a5866302ee061459782850f5e1a62108c26b056a1e7427b850d0c16169c2858a41092a087413588a10e2a106434e81c907b207c410883cf02ee1edc331469d8f3a10a627b850d0c16164c37d865e84d713dc135828b0f3a14343058593088613a4546426b87be1b443ce84f70a1a182c135850b092e0a545a583df08520ed433944298b4e2d440bb871f1482061c24a86b5165e0834391821f098a2622135c3df0f3a1a8c1da826b09ee)))) (q (q (q (ReplayFast.packedGroup 6 0xcc441c802907260b34036836d0baa16e42d982810bde0f0a036c059107e0bf40358087131e205a035c7830106001202cc3cd00662ba43e8403380d6205c02c8841018a01ac40b8059108200043f88003011a03a408280330ad20c1403d88390af221ac2b78772806715ec019406b80021fc401680a30f0601dc057883b05961584035880704820364001806d107101ae17e80a300d62bbc42040af85fa028c03588410f0602bc062caef100d02be133807700021fc4120817901e220e2051c0af00060b9c051403180021fc401680cb009e00c441c89af0c8102be41d80010fe200b400180df10720e4c06580af10822bd42df88bb144a071a057c40d1109016617e806b00021fc4010802d00f203b420189510006043c18d80df0af620e44678af510760b9c02c40a386560162035c78300ee001202cc35d06f5014e1968b4105ca0b9c4218783010220cc0308776800b20f400087f10f06006c0168005145220fa002c35500d61e0c0028377065201060628838800b1e0c029804109461b4c41682df00c220ec3e88005015e201a029c3ff00021fc400d802d10720b541c98b0c809b00043f8801b005a0d541ab883d139220ea024c921008d00660ca8821033a20cc02981208007013400c86d3003220cc026878303b2000c01e802d087a012447b819503321f5200cc04d0092013407781950f060764001803d00021fc4051808d100e022c41f807d004200b4088856106360c7c2a5883d04c22b2438a8125108220c41a28019102e0d840f28845106e03cc4b1404d907e0764001803d00021fc402682e310760d0c46e88170572008408b87ef00b1000e0298821000606540cd819d139e20ca001c83f00fa00043f8802100aa1554467820b108607640a680310146000c016804d11ba0ae417188171076101c4c38343054e03ac076844d106e221c420420b829a21e40ec414d84c603be3c1802d009223da051c1d9107e00043f88021005a082c130825501de1e0c088856111ee0c6c2a481951176028c1c782a904c600f40a68299087a0be2154c0010fe20084016883f03b2082c12a80ef0f0615842a488bb01460e3c47b819502220c6c5408263007a053421d8ad31066066447c883084c7065402986d70243273c0cd40ef83b20e7441f81d90416095400087f1004200b4131831b0242028c2b2856b0ada179c077884108020ef2077c26100021fc438a8b11100e0f144b98a0b102e03bc31e8836824320fc10581d904c2098c18d8031071e0a641778121108600043f88391064a20fc41d834303b2082c12a807d0e7a0dcc2ea88cf05521124227852a82430e3c1ff8407102e032c0904263907e20ec1a181d90416095400087f10042016212ac2c301e220ea105c1d9107e00043f88021005a20f418f820b0f06095415c878e84ab076401680010fe2008441f883d063e082c3c18999073a20ea105c2d90221076641f8839059a20fc41c802d00021fc44a485550ad201f41c9862300060c620bcc0010fe20084016856102220c6c4398715078a03644034117868600043f880210586016418f883d063601f401684070aea175c2be810f098603b44038715108103d6198899a8033101400c40f185721e3c15c80f106520122078c2a104c221cc1ec83db0a6e0a6414b883f007a2c1410886da81b300043f8808d0a8e15242b6855301b203c40778841106e0d7c4fe8a55022d01ee00087f1011a00b403d86230f06037c41c4033918e0d5400087f10ae2035c01988331236072c105403380021fc404680e90ae203641e288c701ea21140168085021e21ac41c80010fe2023401686230806159442085bd074600cc41d40f5805a07340ec883300ca20da06fc26100620bb4516407b80021fc40748307107e01fc49e8241108220e41d1886b10760f1416580bc80db0f144354065810a1702002c34f06aa0ffc000802d00a6095440b80f514ba06c4036806501e620dc0e88a55012a20c4419819901be082449a87830596185c2a385830b7a00140bc406d86aa01b403b807b0f0620cc46d891b14aa211441b852507da20e4130886b04c60ca41ed8ae70c9d01b61a788d300da233c1e28af510d620e212ac34f005a03b403c88bf036203f446340af87fe00043f8808d069e00b425a83c510d620e457a8aad0c4502ae57089030f29000600082f307be023c12a883901561e0c16a80ae85e7095441c800107fe00b42a685e507be02ac3c182d5078200041ef808f113a0b461f08422815f00b4057401f803e243212ac08f16b20f7c00040fb866220f41a082b905c60b843c18843010606942e88559036203ec4ac41b78a8a1e0a0d2c31b06621f8c1b6401980ee00b42b080190a9a21042be876a822f20c42568832809320fc16c8782804b21cc1d340018002009419580488223158403b88f480930004344802480670d445094025806600943e84033924a01243c18839107a00b40c740258066009448540e786360c844c887d0818f1e0c01685610da620b446b87d08003009441f8117107200ec00084070221000608b8839004a000401d888080032494000405783d220ca000c83f102e039c42081171072031c15c8783000200643e84001810e00b4436823506360cc441e834106da17542e9854b0b92243458d800110420c0c46b81a513f220cc44381b7106d) (ReplayFast.packedGroup 6 0x660018783008200a441f8005107a007c010817d108a0d34001878305b200ac4208401003100ae1d1801e8053007c1ab83348043210c001878305ba19ca001c01f073a000c40b80010fe200b441c8393019622141ef8630803f20ec0018817000a20f400087f1005a007c41f8021110a1e0c163801b01060122010c01f107e000c40b883b000a20f41ff802112ca1f4403e831f10ee0ae40184021803e20fc002883d10760d243c182c70031007e0018817081e000c40b8005107a20ec12e80010fe200b444287830036012c16587d115e2019c59e85c30b6e20e42f28aed07260c6c1df8a8708450066002883d00021fc4016801b010602ac02388390a9e176c1b6831b000f0c7c05340038032000c3e880211072001c18d899a800f001c00c883f080a021c002883d069603b401688bf0032000c3e88021107200dc00f81b1005601340198845037200a4419404d803220fc41d82c3000a20f412e88cf00320a9441f403384be187c0be83650a12119403a839f09de02dc14e8a9f024e07c2015c019000e20fc2028087000a20f42ea83708053006400187d1004220e401b81bf10620cec4ea4021803e006400187d1000e20fc2028005107a00b405586c2803f001c00c883f080a021c002883d069600043f882b9003e20e4014825b063a0db42ea85b915d5007e00f883b0032000c3e88007107e101407680fb1335007e15c801900061f44003883f080a021c002883d04ba007c41c82a5119e1754015401f800a20f412e8007003220fc202808706960c741b685d5119e0a9200cc005107a006441c800700021fc400f880700420f145374021803220e400380010fe20e4c201802d0042177c01982b9077900ce01085df00021fc4002883d000e006441c834b0726100c12d802d04920ef42f682bd0b9220ec180835712390086002883d000e17ac124401f811a0f1c1828a2312e500662a287830032201c07e807f000a20f4003834b01da00b4201804d02c21f3a00cc78300fe00043f88005107a001c1a580ed005a0f1c4b988c30ada24b42bb81b1021a08fc0ee8056800f2104002883d000e0d2401940079082001c00c8053107d006600c8845000e1f4c3c1801f0a8a20e200fc00710820af4019400780322114003883701d6210400087f1003e1e0c00d807f00b201b200fc019108a001c41b88410042007c02cc1bd020a2932010c841010e021441f8833020a236a00fc019108a001c41b80eb0ab6154c2ac8577003e1f4446985b9005a22fc032891f07fe20cc41f837f10fe0bb442180611071007e07580010fe200b45298065021a0654419823f12cd0066003883701d600043f881c5003e20e403187d1004201e4001801900da06da00cc841003201643c1401980c61f4400180010fe201e40038837038a03ac42083a310760b242ad88430aa6232c00c8a5280c7007c41c884100c60ae4029883f06b20cdc0354063800e20dc0e280eb00021fc40318783003601fc036c8b91219018e00f8839000e20dc0e2884100c620fc1ac833705da01ae204837880c7021c2038b290bb600ae0d2899a803f001441e8007106e03ac0e2801f0f0600043f8802b00c61f4403c8321144e156a031c2b9114900ae003883701d6071400f8783108200ac0438079010a20fc3e8883310fe210c03085b50b7a0afc41d82e706710186002883d04b600043f88393005209fc13d842b06360184410402b800a20f407581c5003e1e0c12d80010fe20e4c01488d30b72039c13d401f85aa01fc45c801e800f21040848001020e001c1ac89bb106200ac41c80630f06035416a807f003e152c443884512c603a4403809512e1018e4208063110e2112031c02b1082041c00383591376255c002883d1062126c41c883300c60bc44658821036616342e6891d01b5018e41881bf000a20f424d883910860b4c031883b05ce19ca031c2bf0896157a015c007036e21040158059859600ca015c07f00021fc400d8841020e001c1ac89bb106224342a48553167a1f4402a84ad032a20cc0e581e6800f00043f8802d107e101c0038783003623b2003c83f080e021c4208005107a00043f88053005620ec0038839063a01b40314007907e2104443884500a6021c203802b1076001441e825d00b2210c177800680c70c74576405980b226da003c003000d016646785d50ae900ae4438845020e001441e8363005601d44dd81b1039620c441980890bb215cc2f888390982097c171895280a70b0c019c3a3107500ae0028887020e26ec4fc4007914a1f42002c0330fa2001401580071082016440380010fe200b402f832d066220fc41c82cd08020e4c1de80010fe2023401685e11176188a002c007108200cc3e882fd0f0600140358081107e20cc196805300c220ec16580010fe200b459e842310720e4c1b78af4800f00cc3e8833300661f4403180010fe201dc41c802906be0164403808d00661f44016819500f60034015803506220c4c3c18821078a126416a80bd102e05bc0d881811062047c0bd85870a96001c570804704b220fc029883a80f700cc02f87d080ef00cc07a87d080b300cc3e8805910820d7c1e9810100ea28bc071800f0012004404d805d091e26840bf8887039627ec34f406d8b7217542e2405980661f4417e8059107e01ac200834500021fc401689910636)) (q (ReplayFast.packedGroup 6 0x134a013c05f004e00c40218af104ba01742df80510f19010e3b780430f110176578825d133216fc3a18051823a14e2018c78b00861dc200dc94503fa142c00d877d0f021dfc57885bf0aa613d44cd87408037030400d83bf0bca1534561890d0106102c409401f813e2914050838501b626ba006c94503fa140c287801f013e0034018804f935e0282018c43d0925003604f894503fa003405080118d5a26ba006c00d128a00c412381fd159600444e782188023251401881fd001a140c2878041092625140fe8051013e140c2878909122602e4008838d010e0adc2ee84ef086e039423f400d928a00c412385030a1e07f424981ad001a010402e8ad70e42013c20c84ef00120a4c1c484d7082a02e202ec9450a06143c24981fd001e1ba44b880b900e225e453680a0809f140c287849315ae1c8420c867501f60052006cacb0306085c27684eb012e2af4221800d104d00c60d78030808702fc31a4031928a07f404c894503fa140c28780310086013c565800f0012004404b889b14d21064249404f813e010402e800f001200441c6808703160644027862d0bba01cc15b84ef079e106416582bd0cfa251c09d405d89ae02e4460805d00de19cc31f8b1500a20e7c31d80808087140c287894503fa2b2c02180410132027c28180a1010f0e34008800901de26ba02ec94100a203a40eb404189da025c5a980411579010e10d86af043100c64a281fd0061007e4a281fd003e00c60ab8159001e25fa012c1a900b9007e281850f128a07f40788031003e00940438abd012e010a043c8d7071a25140fe8098804b007c4a281fd0a0603cc02880c7004a2af4274850f09261ab422140258a0600241c6805f00ba0e9c05b81e312520cec2d5401f8a06143c249894503fa140c079805101ee0404123824d003e078c0d68107157a02e41c4838500e22ccc0728635020a009420880870cdd041e007809701f62b2c20c81b4803f25140fe850301e6014407b850f1226242405c838d01f60e9c21b801f02120f2c1ec83dd10f6041a084c41904de0ff41f08409020f11fc39a866a820325140fe850308da143c249843901f61e4c48480b881f70e3452f40f7928a07f428180f300a2031c07d8101074e13b407b4101928a07f40808107133a25c2083c5030a1e10e421e894503fa11b437481430356094c3c98a6903a2041c3d7823c8203140c4ff40fb8a0625140fe840b0f8903de281850f128a07f4021838d013325044608252808714b455e4031928a07f401a8051006100d60d08651056d00c607d80f10a0625140fe89af073e0e8c01880350c6900c64a2850f006207f40068acb05420f5c021800f0022025c277849308721c84063824715f5010e4a281fd0172250403880e5067a10441f2403183fa010c05c894100e20adc0188268808700444ce82b71226031a01ac94503fa003401a805c801b002400680418e0a02e201ac94503fa03dc56582a1073e0e8c1eb80fb135e140c2878035048e235c0f181a314b200943ab8493008601040e08b2708220f9418d809902be011437287ec81331d6c3a7875d010e026201ac0c704a6223401a88c10296025c4a540f781ee24dc4a040fb8a06143c4a281fd12f201c405c838d012e1e944a340f1928a07f407880fb10e204040478b2c820325140fe8ad50ea61fe407ec2d90ce503ee4a281fd15aa140c07987530fee03d6165867281e325140fe80f100a2036433940f3817a02b2078c0510ce61c344bd81a10fea0b543a940ef89de10dc14d40e9817e031a073c41f08b621cc2524031921200c2071c4fd03f503863fc80170fee0aec3fa40df835e00bc29f40db85c22af206cc45105aa0b2c42440cb87b61a0a063c7550e2605a40b187de803300643b2815d0ec503160e687bc817b0e141f740af87c61f044d740ab82ba1dea054c7c90f9a0c743e540939162088c2d8815d0125029e5188a01135d028e20c82390085027642887688137229c30681f30c5e143204ac413143a04f423c89f0812304f40fb81bb072a1662046c2270e460272044c4a114b1021e1db805681030f3c165878507421de201dc03b034202a45478437012101fe09a87ba80fb29b40be8a8a80f70ea433940779486272a036c3870559019e038806680d703842f9406780e61c6a032c4c516721e8c0c0879c80c71064006829514c21cc410e89cd09ca01cc188406196a61b6202cc3df03920f8c02c828b052a12541c086db169611040bf84e3034e1174268820310c10166221849709d61bd44d8405787621c0a029c13d03be04fc36a404d84ea12cc241813d086a2872025c28b0cd101261f88a8a808f01042d1897a808325ec438818c806712dc29d40318452094a016c50b06ea0842015c9750cae08c2014c151000100963f587fb02be1d7a00fc913003d00862e58024803f079c56c8abe80331d8440181631009001e0ac8505140d0016257861280070544426400180020c6c0108839003e006416f883f000a001c41e4001805a000c3c18019057200043f8801b003e008441c82df107e020c023854f0bb60014581883c8043006415c80010fe2000c3c1801b003e001441e802d07260ecc41f82e500421524063402180021fc41c9802d00061e0c002883d04b6007c00c801b05720ecc41f82e5108605b441085b704f60c6c1908a870fa1) (ReplayFast.packedGroup 6 0xa6c20c80411541008e1c285070006008c01083db007200240174039911a109c3cd402f80c200ea013c0090006008403084c5083e17dc3d78014804700041ef8003004600840308039004e2a840048507070a0f8c4d7830d011e07c2013c419083e109c0b380690cc6081408d881d004e17bc290400987c6000401180030042002c00481f100720e1453d867302ce0f7c1c0802f0d2e108c01e8201059d00be01c802f132210c201cc01d00050086001872307c60f6c00181870a0e195c35984a90a5e29bc01083088047000c006803907c6195c1ed8023030e1acc29784a88047000c1f183db0026003403280010e92271c03180b30045000e1c28003001a0f8c01c83fb0086141c0c987ad12461efa022c74d0351010e001850707b614f404480030a0e00e41fc83db0a7a185201cc7a710fa01f452c8943135d00d62838aa707ee14f42504023802a07c44d28aae80070d9c34b400180020f8c0118003071622dc1458a4508461a5a018c8fd035d008e1ef80310bde00c40118001051609cc01a83e30a521ccc58f842c806b146c06540318046000c000828b0d1e1c5c1dc86548047000c002c00d138d00064d78003000200e44494001800600144e3800309620f8c4d78235035a056c1ef800511920002002c3e30846000c25889af07be003411a80050922232417d82f6800b1ba402c872080070f8c1c28463008626bc1ed8045009e000c00286630dd2008c543853e804708d40d74005855e008c3c381af0c1e1092001c03105660ac4157838508c60f8c02f8043135e0f6c02280a507d600d400684d50006108c19380050f261b7435d40038e66198c00286e908ba124458f8002806b0e1423183e300be010c1f5803105660abc4d78045014a0d9c02885031366251426c8985009a00d2028c20100521cca018c03107c6010c4d783db008a013c052838507be118c05a8a6f019222541be879706b60d643098251074e09c40264031808600c44d7404f862a21cc018c92505e9004e0098030808b010c1ed83e3070a011401886ec808b010c4d7892500860f7c1f182af135e1964036837d05e900c6213803080870f8c4cd804305060a2c1c2846307b601140a58129006306140184045947600ea021c28b070a118c1f180450846014400686fd00860f6c02b800f07be2d2c0bb813113c2186c283804f0d2a11740e1404380860a0c1c2846315460374537405180860a0c1c2846300a22d3c1ed83e3062e01440228043051609cc1c284630f3e108c28185070a1201543994051808a014402bc6ad0d7d01461c2846307c62d2c0bf805f0f690116021828305160e14231804514ae2a92022c28b070a118c48a850309e20f8c1ed8645026a0a2c02286fd00a10156329820110a6085417f40518a12140c3998507051609cc1ef8433009f1c64388872f044a1ae2022c645064e1a8a021c28b070a118c0218507122a0f6c141838508c602cc5378045009b005454f8b36808b010c283838508c60f8c0c98b4a80870a0c0818043070a118c1f18b4b03a208f40c1803a8087040c145838508c60f8c1ed8a6f0296045409289190f5900ee0598014806b1b44005879e8063129c2e384aa8003108c08d8207004e0004407815f0ed9009e08586388047106c4f5401d8cae141c59180050996128200dc69d1511005e01a80f2801b003400b85010a1e121c3464017801a006c09e894503fa1404119850f090e122c3398017070a029c00e809f07c626bc1ed83df053600dc53a8381007a1d0455e878110e60dac3bf83b7063e19da00ec673027a0f8c1ef801d04ea19241db86f0803b029c00e851300761dea00ec0af0ea1005e09e894503fa02b4050801704f20a5c3ac81cf0fc9005e4a281fd08e619cc0508017076e0f8402b401b8a02143c243848b08e625140fe8673008a013432483e30142005e326873701210036006801b004e0f8c00b8235001a009c00d8017127e003401383e31112140c4a281fd0036005c05e82e107b6068415883110c4e055c17282e91366144c15c801d004609f4018881310220c8c0544031818618da011c02707c619ea00ec38f0a16008c13e815f003a00c40618835121900c640c87c70642206a011c13d0cf1005e1f183851366222428182b9128a07f411f89af05c20bbc1468af9159629b455e8105148a010c126824700be1d5c00b80310046134c0ca8adf067e0144075804e80a31f740af874e809f01e44a7805500a22c3c2a840318ea21f6c3ec82db1169009e00d800d13662224281894503fa02b4027814f14620bc4174803112aa009a018c00d1112013c17482f1128a07f4518814f015a006c23989b30061013e00d804f00de0032028c0510ea501be4a281fd015a26cc038850312aa2224239806f027a07d42cb858103b605c40a8869080e3094c02188c080df02b4037805d0ea501be056863300a201760a8872480a3030c3ee4031832a01dc07081510061013e006801b128a26cc0fe80ad049a25044778043801e29140ab80c6806300fc345813d08de15fc0ba81db01bd009e00b814709a61f7c3f487e50fce28d431a401f82b629441f4401b928a07f404f804f128a07f4050894503fa140c006888905c20bac17789b3003e0ae41c7838507c60a345368abd0eea022c57c801b004e030409e8654804f009c126899b035e))) (q (q (ReplayFast.packedGroup 6 0xf8c4d78889128a005c00283df001a0e0405a80cf0022000c16089e303d6134c02d80330cbd00460188005070a00dc05a8a7307be0f8c44489af002e012c00a800d00522cc41d2801106d206bc01a403780620f8c00a89af1112005c0258385001a05f412f861d0536265c01b8369086200d628d87c28067065c07e8670806300140648944802b0014524838507c6054c281804b1112146c0188295050e10dc0598033002a2a5c01a813303a61dd453640358d52119a019c30d002900c64a280c9135d00be0068006805703d44114029878a0ff2011c30b0d0100861878680802f10f43e04007800e1a5a009c02b0e49001e0108367002e1b7c01183df000e173c00980a302ee002401485910b36169430887a90e3a2cbc35e40299506108a011c01700022cea010c0130a161254339848506ce1b7c28c8a40802f1b7c32f8139002e001c0118028802f004c27b8429005e1c7428b865f0272004c5a2809b00661082009c0170026008200bc3e1002e17bc024401386ce004c5728187083e052435080170086142401a80310b9607bc02282b30a122af405a82aa806b0f841b3801307ba1a0420f80170bde010c0008ae5097200f401a804713ea11cc2ce84f307ce1c5a009c0170bde004c1f0804987c61c1a009c3670026108c20f85090712115c277401386ce005c021841f0026011c4fa84730e01011e20f812b02aa131c253403d86ce001c23483e30dfe1d9c1ed80e6806313bc350814904da05240c383d48043013c00bc0170ce612143d4860b0b262a0c2f18030802f105c00b8020805f19a414487b0803b181402986730f4e011c00282c5005e00340f58049017600f443e83d909fe0ffc1f889750f8a040c12b805114de033c064820904ca0f3c06381d705961d1c00c801d0985014e02480470f4e21f427f82eb07e21f1456e4049808e1e9c0be8048808f21f400681ff008e014c3d382e510fa033456e4053808e22dc01787a7091a02ec02c803d07b20ffc02f83770d02137400681eb079e015409c800d0c021e9c23986fb0b2e160402987b910ca1c92029c6fb0b2217a42cb858f0bf21e9c239800d0a16286c0588ab70e8a1b2426f8053033e063c1e440558c021a9c04a86a4808f25d402a87a7005e015c302845b008e124a02bc87d12ba0fc43398059007a1e9c54582c500ad016643e800d00b203e406940598f4e2b741788409088a039201ec02f028e2acc02a802f0f4e051c5598673001a07ac21e8a490b4613fc465897b013a102429a862501b219740ef8666805f18141f8802f06b613fc29a8adb0c2900be01783f115160d9420884ff023214d2017c05900be00bc01e87a7087a1e1c1f083df053d017e23f82f50ce50166017887d0f4e220c4658adc805f00bc062800d03d100be0d781a907c20164017805b07e62a2c1cc805080b701d44dd849c80b313fc20485350c322a2a02bc0d9079e1bdc16b82bd0155013600083850c4100a60218673090a00a2018c043042200c423086f9052100c6339804304220f84018404b87b61a02021c043084604d43d88b448087010c33983e30061010e16881350a161b845a240418446150201dc2770ce500d6213800f031207b401d812f14f900b62d4856280571c9c25d872c805301fc5a2400786ce00ac00385ef0a160104100868b0cca08840a8847d0f2200a4330865b03aa055c09689a0805700ac020802d026a00d2020c02b056a1c7c1b3403b83da1cfa01ac70b168900c61d7804280570d9c0158975000e040c304402589c2147c04a401d960e035a003c01d000e00d436f804d0062009424480570a4d009601a86df009a00c4108805b0a0e017c274841d032606a40f180410e95001e28386df009a009401d80070282050c020c22f045a2b7c25085890e51001e0128507006a00ec026822f0dbe2b7c033858900b203fc003850b05ea125a003c6df042201343568289035a0104003805f005a10743cc403b804a00d436f804d006208440d481af067600ea018c025009a1b7c0a18141045e08b428380750b120fe439440258a0e00d436f804d0a1614d4299804b049e094c1018113099200c4526832700b606ac28c8024809701340f185070095017e285872b04210136026805f07c2016400e864507c611aa02fc01d0a0e01641158a9b115201ac299404d80b2017c36f82110aba168c39881350d520c9c026405f8dbe08445498507045614cc54d82a300b2142c0358899113e13b40f783e51602080c2d186ec80b30fdc142805f07ba108c09a805907b217bc3d0850b07b6018411d83ab08ea2d12030c88f0a3a1ac435a405f87ba0c9c3804059850a2d241fb87ab07ba084424f84570c51015e43c88a50f6d00c63d68b250016017c018405587e201463d98604809f051c211404d911e136c43440418a0a092c0208211160a1a5a020c505082e26b4147844307c2110458284cf0082091c025c4a10a69010e1da870280830eec43c80d4800f003400384eb04d5001e2758443008213b4267800700861334273870e808713ac273853308e214c4107822f06c61b8a020c4590dce195c1978a0c80771ba410e8ac680731c24366402f81f20fd42084027943a054407185908047012c5a2402194ca084200bc6851262162a004c187011a028a001c0090042000c0008027004601842838385002e) (ReplayFast.packedGroup 4 0x11c01f8525070600ac010802306f60072004c005097600dc25c800315ce05dc37d85910b4a2cbc00a800b083206540a28a40800b088c3258003897612f425f84470a4612e40a880090446024c56080030b3e168407685930b4e16bc0f98243026a04dc0f0816902d600140268013001e1ada009c4b9009e004a002c1e103b6024c111800301da034432f80050412007c0d481af0ab615bc06b804304260064014880880871e140148846800b148c02180050d82003e2c28b2e800b0014091800f0f0900262238523007a00dc00b8ae7001205dc0178015041a279c23b404f946e2a444d18187009e13ac4274049844613e40fc86cf0b3d00e60008046805300c4452400f8092033c014400b801e002c49d8189094d007602f843d0019001e00e8006805f00bc01c4051800e00bc032404f805e2a72026c02f0f71012e45b80068093140c0034047805e1b12022c02f0ccd010e0178236807b00bc3634037805e1b2a01ac487000d00ce01781ea8063123400340298a22001a00bc02f0d35005601786aa802326cc0034005805e07fc002400d9112001a002c945000d000e27d82448003001c1c2800d0a0600540188889135e0f8c02582730a36000c000848b051a01343008af909a611cc44881eb0f72017440f40039112005424980150062)) (q (ReplayFast.packedGroup 3 0x1a340068473008a003c004803b000a006c2fe86990cbe01443494001808a000c34c80070002002c008867f00f61a1a005c0270d19000e00181510015003e249800c8017088c23d4009800219fa002c13d0c0e000c50e813d0126164402085ad06a6165407681b9010a228c01681650bfa1302001c003000a054402440058006009401c800d000a000c25d84b90012114c0718591072207d2004c473082613e4291815108aa17ec2a181f9043e00dc00b8a91005d00162178003800a00f40028003032a12ec22384b9006e2b9c4d4815b05fa1bec2cb85910b0217a42ca800908e600c401980010542054409c817308ee) (ReplayFast.packedGroup 0 0x1804b00021a42001c0010006003401a86908007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16268 : (runProg 6 (evenMask 217) (s16268,get4 s16268 0) p16268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h56 h64 h72 h75 h78 h84 h90 h91 h107 h108 h110 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R (R (R (R Z4109 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4110 u14 14) u56 56) u78 78) u120 120)
  have u5 := (R (R (R (R Z4111 u14 14) u56 56) u78 78) u120 120)
  have u69 := (R (R (R (R Z4112 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z4918 u14 14) u56 56) u78 78) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4949 u14 14) u56 56) u78 78) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4963 u14 14) u56 56) u78 78) u91 91) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s16268 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z7158,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R u44 Z2459 44),Z3824⟩,⟨(R u7 Z340 7),Z1738,(R u20 Z2681 20),(R (R (R (R Z5033 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u71 Z746 71),(R Z1893 u5 5),(R u121 Z3046 121),(R (R Z5751 u56 56) u120 120)⟩,⟨Z1053,(R (R Z2082 u72 72) u120 120),Z3512,Z6801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7491 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u27 Z1554 27),(R u121 Z2547 121),Z3878⟩,⟨(R u26 Z456 26),Z1764,Z2758,(R (R Z5274 u56 56) u120 120)⟩,⟨(R u1 Z823 1),Z1931,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5850 u56 56) u120 120)⟩,⟨Z1103,(R u107 Z2232 107),Z3575,Z6857⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z7594 u28 28),(R u20 Z153 20),(R u20 Z153 20)⟩,Z1614,(R (R Z2608 u118 118) u122 122),Z4839⟩,⟨(R u44 Z561 44),Z1822,(R Z2848 u56 56),(R (R Z5581 u56 56) u120 120)⟩,⟨Z897,(R u7 Z1981 7),Z3333,Z6717⟩,⟨(R u7 Z1146 7),(R u44 (R Z2267 u43 43) 44),Z3645,Z6898⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z7762 u28 28),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u65 Z1692 65),Z2648,(R (R Z4973 u14 14) u78 78)⟩,⟨(R (R Z647 u69 69) u78 78),Z1847,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R Z5695 u56 56) u120 120)⟩,⟨(R u20 Z974 20),(R u71 Z2019 71),Z3388,Z6765⟩,⟨(R u20 Z1199 20),(R u126 (R u110 Z2388 110) 126),Z3726,Z7084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7330,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1447,(R u110 Z2482 110),Z3854⟩,⟨(R u7 Z344 7),Z1750,Z2695,(R (R Z5040 u14 14) u78 78)⟩,⟨Z758,Z1903,(R u121 (R u107 Z3058 107) 121),Z5778⟩,⟨Z1067,(R u121 (R u107 Z2121 107) 121),Z3522,Z6811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7515,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1582,Z2560,Z3883⟩,⟨(R (R Z487 u78 78) u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z2769 u118 118) u125 125),(R (R Z5307 u56 56) u120 120)⟩,⟨(R u65 Z847 65),Z1951,(R Z3233 u64 64),Z5858⟩,⟨(R (R Z1124 u94 94) u118 118),(R u44 Z2253 44),Z3613,Z6885⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z7605,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,Z1638,Z2616,(R (R Z4856 u56 56) u120 120)⟩,⟨(R u75 Z575 75),(R u44 Z1826 44),Z2865,(R (R Z5644 u56 56) u120 120)⟩,⟨(R Z913 u84 84),(R u7 Z1990 7),Z3352,Z6723⟩,⟨(R u71 Z1161 71),(R Z2316 u46 46),Z3663,Z6938⟩⟩,⟨⟨(R u7 Z314 7),(R u65 Z1700 65),Z2661,(R (R Z4989 u14 14) u78 78)⟩,⟨(R u7 Z707 7),Z1854,(R u121 Z2961 121),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u20 Z982 20),Z2030,Z3415,Z6780⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z2423 u43 43),Z3733,Z7090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7403,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1485,(R (R Z2505 u108 108) u128 128),Z3864⟩,⟨(R u65 Z421 65),Z1755,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5048 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z783,(R Z1919 u69 69),(R (R (R Z3120 u108 108) u122 122) u128 128),Z5826⟩,⟨(R Z1074 u69 69),(R u44 Z2140 44),Z3563,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7568 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1594,(R Z2584 u58 58),(R (R Z4741 u14 14) u78 78)⟩,⟨(R (R Z492 u78 78) u90 90),(R u107 Z1796 107),(R u62 Z2781 62),Z5545⟩,⟨(R u65 Z854 65),Z1957,(R (R Z3258 u125 125) u128 128),(R (R Z5863 u56 56) u120 120)⟩,⟨Z1129,(R u44 Z2257 44),Z3619,Z6889⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z7705,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,(R (R Z1655 u94 94) u128 128),Z2623,(R (R Z4886 u56 56) u120 120)⟩,⟨Z583,Z1831,(R Z2872 u120 120),(R (R Z5660 u56 56) u120 120)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u7 Z1996 7),Z3372,Z6734⟩,⟨(R u71 Z1169 71),Z2334,Z3689,(R Z6961 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),Z1706,Z2665,(R (R Z4995 u14 14) u78 78)⟩,⟨(R u7 Z720 7),Z1863,Z3018,(R (R Z5735 u56 56) u120 120)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z2054 u56 56),Z3445,Z6787⟩,⟨(R (R Z1282 u90 90) u91 91),(R u107 Z2433 107),Z3756,(R Z7097 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7415,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2538 121),Z3874⟩,⟨(R u75 (R u65 Z428 65) 75),Z1760,Z2719,(R (R (R (R Z5055 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R Z809 u72 72),(R Z1923 u69 69),(R u62 (R u57 Z3129 57) 62),Z5841⟩,⟨Z1079,(R (R Z2186 u108 108) u122 122),Z3569,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7589 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1602 u91 91),Z2590,(R (R Z4749 u14 14) u78 78)⟩,⟨(R (R u75 (R Z540 u67 67) 75) u91 91),Z1818,Z2825,Z5575⟩,⟨(R u26 (R u20 Z875 20) 26),(R u110 Z1965 110),Z3319,(R (R Z5870 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),(R u44 Z2261 44),Z3635,Z6893⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7746 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u1 Z1663 1),Z2643,(R (R Z4927 u14 14) u78 78)⟩,⟨(R (R Z621 u5 5) u14 14),(R u44 Z1836 44),(R Z2876 u120 120),(R (R Z5684 u56 56) u120 120)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u71 Z2012 71),Z3382,Z6740⟩,⟨(R u71 Z1175 71),(R u126 (R u110 Z2377 110) 126),Z3694,Z7054⟩⟩,⟨⟨(R u7 Z336 7),Z1729,(R u20 Z2670 20),(R (R Z5006 u14 14) u78 78)⟩,⟨(R u71 Z739 71),(R Z1869 u108 108),(R u57 Z3029 57),(R (R Z5744 u56 56) u120 120)⟩,⟨(R Z1044 u5 5),(R Z2078 u72 72),Z3470,Z6797⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u107 Z2444 107),Z3780,Z7102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7307,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R u44 Z2461 44),Z3825⟩,⟨(R u7 Z341 7),Z1740,(R u20 Z2682 20),(R (R Z5034 u14 14) u78 78)⟩,⟨(R u75 (R u71 Z748 71) 75),(R Z1894 u5 5),(R u121 (R u107 Z3047 107) 121),(R (R Z5771 u56 56) u120 120)⟩,⟨Z1054,(R u57 Z2089 57),Z3517,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7494,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1560 27),(R u121 Z2548 121),Z3879⟩,⟨(R Z462 u14 14),Z1765,Z2761,(R (R Z5295 u56 56) u120 120)⟩,⟨(R u65 Z840 65),Z1937,Z3211,(R (R Z5851 u56 56) u120 120)⟩,⟨Z1105,(R u107 (R u75 Z2233 75) 107),Z3579,Z6858⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z7595 u28 28),(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2611 u118 118) u122 122),Z4842⟩,⟨(R u44 Z564 44),(R u44 Z1823 44),(R Z2850 u56 56),Z5586⟩,⟨Z909,(R u7 Z1984 7),Z3339,Z6718⟩,⟨(R u7 Z1148 7),(R u44 Z2268 44),Z3647,Z6899⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z7798,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R u65 Z1694 65),Z2649,(R (R (R (R Z4976 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R (R Z649 u69 69) u78 78),Z1848,(R u121 Z2955 121),Z5696⟩,⟨(R u20 Z976 20),(R u71 Z2021 71),Z3390,Z6766⟩,⟨Z1210,(R u126 (R u110 Z2391 110) 126),Z3727,Z7086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7398,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1461,(R u110 Z2484 110),Z3859⟩,⟨Z387,Z1752,Z2700,(R (R Z5042 u14 14) u78 78)⟩,⟨Z777,Z1905,Z3071,(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),(R u121 (R u107 Z2123 107) 121),Z3524,Z6812⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7517,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1583,Z2576,Z3886⟩,⟨(R Z488 u78 78),(R (R Z1791 u3 3) u43 43),(R (R Z2770 u118 118) u125 125),(R (R Z5518 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R u110 Z1952 110),(R Z3234 u64 64),(R (R Z5860 u56 56) u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u44 Z2254 44),Z3614,Z6886⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z7607,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1640,Z2619,Z4861⟩,⟨(R u75 Z577 75),(R u44 Z1827 44),Z2866,(R (R Z5647 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u7 Z1992 7),Z3353,Z6725⟩,⟨(R u71 Z1163 71),(R u110 Z2323 110),Z3665,Z6940⟩⟩,⟨⟨(R u7 Z316 7),(R u65 Z1701 65),Z2662,(R (R Z4991 u14 14) u78 78)⟩,⟨(R u7 Z713 7),Z1856,(R u121 Z2962 121),(R (R Z5706 u56 56) u120 120)⟩,⟨(R u20 Z983 20),Z2041,Z3420,Z6782⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z2425,Z3750,Z7092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7406,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1487,(R u57 Z2509 57),Z3866⟩,⟨(R u65 Z422 65),Z1757,(R (R Z2715 u84 84) u120 120),(R (R (R (R Z5051 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z790,(R Z1920 u69 69),(R (R Z3121 u108 108) u122 122),(R (R Z5832 u56 56) u120 120)⟩,⟨(R Z1075 u69 69),(R u44 Z2151 44),Z3564,Z6830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7578 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1595,(R Z2585 u58 58),(R (R Z4745 u14 14) u78 78)⟩,⟨(R u107 (R u75 Z523 75) 107),(R u107 Z1799 107),(R u62 Z2789 62),Z5562⟩,⟨(R u65 Z856 65),(R u110 Z1959 110),(R (R Z3259 u125 125) u128 128),(R (R Z5866 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R u44 Z2258 44),Z3620,Z6890⟩⟩,⟨⟨⟨Z247,(R Z7735 u28 28),Z247,Z247⟩,(R (R Z1656 u94 94) u128 128),Z2632,Z4887⟩,⟨Z589,(R u44 Z1832 44),(R Z2873 u120 120),Z5665⟩,⟨Z956,(R u7 Z1997 7),Z3373,Z6735⟩,⟨(R u71 Z1171 71),Z2336,Z3690,(R Z6993 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),Z1712,Z2666,(R (R (R (R Z4999 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u7 Z725 7),(R Z1865 u108 108),(R u57 Z3019 57),Z5736⟩,⟨(R (R u20 Z994 20) u28 28),(R Z2055 u56 56),Z3446,Z6794⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2435,Z3757,Z7098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7417,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2541 121),Z3875⟩,⟨(R u65 Z430 65),Z1761,Z2735,(R (R Z5244 u56 56) u120 120)⟩,⟨(R (R Z810 u72 72) u78 78),Z1924,(R u62 (R u57 Z3130 57) 62),Z5842⟩,⟨Z1082,(R u107 Z2226 107),Z3570,(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7590 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1604 u91 91),Z2596,(R (R Z4750 u14 14) u78 78)⟩,⟨Z546,Z1819,Z2836,Z5576⟩,⟨(R u20 Z877 20),(R u110 Z1968 110),Z3321,(R (R Z5872 u56 56) u120 120)⟩,⟨(R u7 Z1141 7),(R u44 Z2262 44),Z3641,Z6894⟩⟩,⟨⟨⟨Z292,(R Z7753 u28 28),Z292,Z292⟩,(R u1 Z1666 1),Z2645,(R (R Z4931 u14 14) u78 78)⟩,⟨(R Z625 u5 5),Z1837,(R u57 Z2938 57),(R (R Z5690 u56 56) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),(R u71 Z2013 71),Z3384,Z6742⟩,⟨Z1182,(R u126 (R u110 Z2380 110) 126),Z3696,Z7068⟩⟩,⟨⟨(R u7 Z337 7),Z1734,Z2674,(R (R (R (R Z5009 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u71 Z740 71),(R Z1870 u108 108),(R u57 (R u27 Z3031 27) 57),(R (R Z5747 u56 56) u120 120)⟩,⟨(R Z1046 u5 5),(R (R Z2079 u72 72) u120 120),Z3471,Z6798⟩,⟨(R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28),(R u107 Z2446 107),Z3792,Z7104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z7309,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1445 u84 84) u91 91),Z2463,Z3830⟩,⟨(R u7 Z342 7),Z1741,(R u20 Z2686 20),(R (R Z5036 u14 14) u78 78)⟩,⟨(R u75 (R u71 Z749 71) 75),(R Z1895 u5 5),(R u121 Z3055 121),Z5772⟩,⟨Z1056,(R u121 (R u107 Z2112 107) 121),Z3519,Z6809⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7507,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1566 27),(R u121 Z2550 121),Z3880⟩,⟨Z470,(R (R Z1787 u3 3) u43 43),(R (R Z2766 u118 118) u125 125),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z1940,Z3231,(R (R Z5854 u56 56) u120 120)⟩,⟨Z1108,(R u107 (R u75 Z2234 75) 107),Z3589,Z6864⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z7596 u28 28),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2612 u118 118) u122 122),Z4847⟩,⟨(R u75 Z573 75),Z1824,Z2862,(R (R Z5614 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R u7 Z1986 7),Z3341,Z6719⟩,⟨(R u7 Z1149 7),Z2295,Z3649,Z6900⟩⟩,⟨⟨(R u7 Z304 7),(R u65 Z1695 65),Z2651,(R (R Z4985 u14 14) u78 78)⟩,⟨(R Z651 u69 69),Z1850,(R u121 Z2956 121),(R (R Z5699 u56 56) u120 120)⟩,⟨(R u20 Z977 20),(R u71 Z2022 71),Z3412,Z6768⟩,⟨(R (R Z1229 u72 72) u84 84),(R u110 (R Z2396 u78 78) 110),Z3729,Z7087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7400,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1469 u25 25) u30 30),Z2489,Z3860⟩,⟨(R u1 Z392 1),Z1753,Z2706,(R (R (R (R Z5044 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R Z779 u14 14),Z1909,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5783 u56 56) u120 120)⟩,⟨(R Z1072 u69 69),(R u121 (R u107 Z2125 107) 121),Z3525,Z6813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7529 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1588,(R Z2581 u58 58),(R (R Z4734 u14 14) u78 78)⟩,⟨(R (R Z489 u78 78) u90 90),Z1792,(R u62 Z2777 62),Z5519⟩,⟨(R u65 Z851 65),Z1954,Z3255,(R (R Z5861 u56 56) u120 120)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u44 Z2255 44),Z3615,Z6887⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z7632,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1649,Z2620,(R (R Z4865 u56 56) u120 120)⟩,⟨(R u75 Z578 75),(R u44 Z1829 44),Z2868,(R (R Z5651 u56 56) u120 120)⟩,⟨(R Z915 u90 90),(R u7 Z1993 7),Z3355,Z6726⟩,⟨(R u71 Z1165 71),(R u110 Z2330 110),Z3670,Z6941⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u65 Z1703 65),Z2663,(R (R Z4992 u14 14) u78 78)⟩,⟨(R u7 Z714 7),Z1857,(R u121 Z2963 121),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u20 Z986 20),Z2052,Z3441,(R Z6783 u28 28)⟩,⟨(R u121 Z1279 121),(R Z2426 u43 43),Z3752,Z7094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7412,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z2512 57),Z3868⟩,⟨(R u75 (R u65 Z424 65) 75),Z1758,(R (R Z2717 u84 84) u120 120),(R (R Z5052 u14 14) u78 78)⟩,⟨(R (R Z805 u72 72) u78 78),(R Z1921 u69 69),(R (R (R Z3123 u108 108) u122 122) u128 128),Z5834⟩,⟨Z1076,(R (R Z2161 u46 46) u58 58),Z3566,Z6831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7581,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1600 u91 91),(R Z2586 u58 58),(R (R Z4746 u14 14) u78 78)⟩,⟨(R u107 (R u75 Z526 75) 107),(R u107 Z1805 107),(R u62 Z2790 62),(R (R Z5569 u56 56) u120 120)⟩,⟨Z864,(R u110 Z1961 110),(R (R Z3260 u125 125) u128 128),(R (R Z5867 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R u44 Z2259 44),Z3632,(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z7742 u28 28),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R (R Z1658 u94 94) u128 128),Z2637,(R (R Z4891 u56 56) u120 120)⟩,⟨(R Z598 u108 108),(R u44 Z1833 44),(R Z2874 u120 120),(R (R Z5669 u56 56) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u71 Z2007 71),Z3375,Z6737⟩,⟨(R u71 Z1172 71),Z2339,Z3691,(R Z6995 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z1724,Z2668,(R (R Z5001 u14 14) u78 78)⟩,⟨(R u71 Z733 71),(R Z1866 u108 108),(R u57 Z3020 57),(R (R Z5740 u56 56) u120 120)⟩,⟨(R (R u20 Z996 20) u28 28),Z2057,Z3449,Z6795⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2437,Z3763,Z7099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7451 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1499 u125 125),(R u121 Z2542 121),Z3876⟩,⟨(R u65 Z431 65),Z1762,Z2741,(R (R Z5255 u56 56) u120 120)⟩,⟨(R u1 Z814 1),Z1925,(R u62 (R u57 Z3131 57) 62),(R (R Z5844 u56 56) u120 120)⟩,⟨Z1088,(R u107 (R u75 Z2228 75) 107),Z3572,(R Z6846 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7591 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1605 u91 91),Z2602,Z4821⟩,⟨Z557,(R u44 Z1820 44),Z2842,(R (R Z5578 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z1973 u118 118),Z3322,(R Z6411 u28 28)⟩,⟨(R u7 Z1143 7),(R u44 (R Z2264 u43 43) 44),Z3642,Z6895⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z7754 u28 28),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,(R u1 Z1672 1),Z2646,(R (R Z4932 u14 14) u78 78)⟩,⟨Z644,(R u44 Z1838 44),(R u57 Z2939 57),Z5691⟩,⟨(R u20 Z971 20),(R u71 Z2016 71),Z3385,Z6743⟩,⟨(R u20 Z1187 20),(R u126 (R u110 Z2382 110) 126),Z3713,Z7069⟩⟩,⟨⟨(R u7 Z338 7),Z1735,(R u20 Z2675 20),(R (R Z5015 u14 14) u78 78)⟩,⟨(R u75 (R u71 Z742 71) 75),Z1871,(R u57 (R u27 Z3033 27) 57),Z5748⟩,⟨(R Z1049 u5 5),(R (R Z2080 u72 72) u120 120),Z3472,Z6799⟩,⟨Z1439,Z2451,Z3806,Z7146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7322 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z1446 u84 84) u90 90),(R u44 Z2472 44),Z3833⟩,⟨(R u7 Z343 7),Z1746,Z2694,(R (R (R (R Z5039 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u71 Z751 71),(R Z1897 u5 5),(R u121 (R u107 Z3056 107) 121),(R (R Z5776 u56 56) u120 120)⟩,⟨Z1058,(R u121 Z2117 121),Z3521,Z6810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7512 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1581,(R u121 Z2551 121),Z3881⟩,⟨Z481,(R Z1788 u3 3),(R (R Z2767 u118 118) u125 125),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u65 Z845 65),(R Z1945 u46 46),(R Z3232 u64 64),(R (R Z5857 u56 56) u120 120)⟩,⟨Z1114,(R (R u107 Z2236 107) u108 108),Z3591,Z6869⟩⟩,⟨⟨⟨(R Z163 u3 3),Z7603,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1637,Z2613,Z4852⟩,⟨(R u75 Z574 75),Z1825,Z2864,(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u7 Z1987 7),Z3351,Z6720⟩,⟨(R u71 Z1158 71),Z2310,Z3651,Z6933⟩⟩,⟨⟨(R u7 Z306 7),(R u65 Z1698 65),Z2660,(R (R (R (R Z4988 u14 14) u56 56) u78 78) u120 120)⟩,⟨Z705,Z1851,(R u121 Z2957 121),(R (R Z5702 u56 56) u120 120)⟩,⟨(R u20 Z980 20),(R u71 Z2023 71),Z3413,Z6779⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z2404,Z3732,Z7088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7401 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1484,(R u110 Z2495 110),Z3861⟩,⟨(R u75 (R u65 Z415 65) 75),Z1754,(R Z2713 u120 120),(R (R Z5045 u14 14) u78 78)⟩,⟨(R Z780 u14 14),Z1911,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5786 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),Z2136,Z3531,Z6818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7539,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1589,(R Z2582 u58 58),(R (R Z4739 u14 14) u78 78)⟩,⟨(R (R Z491 u78 78) u90 90),(R u107 Z1793 107),(R u62 Z2780 62),(R (R Z5529 u56 56) u120 120)⟩,⟨(R u65 Z853 65),(R u110 Z1955 110),Z3257,Z5862⟩,⟨(R (R Z1128 u94 94) u118 118),(R u44 Z2256 44),Z3616,Z6888⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z7695 u28 28),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R (R Z1654 u94 94) u128 128),Z2621,Z4866⟩,⟨(R u75 Z580 75),Z1830,Z2869,Z5652⟩,⟨(R (R Z916 u84 84) u90 90),(R u7 Z1995 7),Z3359,Z6733⟩,⟨(R u71 Z1167 71),Z2332,Z3677,Z6954⟩⟩,⟨⟨(R u71 Z330 71),(R u65 Z1704 65),Z2664,(R (R Z4994 u14 14) u78 78)⟩,⟨(R u7 Z719 7),Z1860,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5732⟩,⟨(R u20 Z989 20),(R Z2053 u56 56),Z3443,Z6786⟩,⟨(R u121 Z1280 121),(R Z2427 u43 43),Z3754,Z7096⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7413 u28 28),Z35,Z35⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2535 121),Z3873⟩,⟨(R u75 (R u65 Z427 65) 75),Z1759,(R (R Z2718 u84 84) u120 120),(R (R (R (R Z5054 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R (R Z806 u72 72) u78 78),(R Z1922 u69 69),(R u62 (R u57 Z3125 57) 62),(R (R Z5840 u56 56) u120 120)⟩,⟨Z1077,(R u110 Z2180 110),Z3568,Z6832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7588 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1601 u91 91),Z2589,(R (R (R (R Z4748 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u107 (R u75 Z532 75) 107),(R Z1814 u67 67),(R u62 Z2792 62),(R (R Z5574 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z866 20) 26),Z1963,(R Z3263 u125 125),(R (R Z5869 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R u44 Z2260 44),Z3633,Z6892⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z7743 u28 28),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1659,Z2642,(R (R Z4901 u56 56) u120 120)⟩,⟨(R (R Z620 u5 5) u14 14),Z1834,(R Z2875 u120 120),Z5670⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u71 Z2010 71),Z3380,Z6739⟩,⟨(R u71 Z1174 71),(R Z2347 u125 125),Z3692,(R Z6996 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1726,Z2669,(R (R Z5005 u14 14) u78 78)⟩,⟨(R u75 (R u71 Z736 71) 75),(R Z1868 u108 108),(R u57 (R u27 Z3022 27) 57),Z5741⟩,⟨Z1023,Z2067,Z3469,(R Z6796 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u107 Z2439 107),Z3778,Z7100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7490,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1553,(R u121 Z2544 121),Z3877⟩,⟨Z440,Z1763,Z2757,(R (R Z5265 u56 56) u120 120)⟩,⟨(R u1 Z817 1),Z1928,(R u62 Z3181 62),(R (R Z5847 u56 56) u120 120)⟩,⟨(R Z1102 u30 30),(R u107 (R u75 Z2230 75) 107),Z3574,Z6856⟩⟩,⟨⟨⟨Z141,(R Z7592 u28 28),Z141,Z141⟩,Z1606,(R (R Z2607 u118 118) u122 122),(R (R Z4823 u56 56) u120 120)⟩,⟨(R u44 Z559 44),Z1821,Z2843,Z5580⟩,⟨(R u26 Z882 26),Z1977,Z3328,Z6713⟩,⟨(R u7 Z1145 7),(R u44 (R Z2266 u43 43) 44),Z3644,Z6896⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z7761 u28 28),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R u65 Z1689 65),Z2647,(R (R (R (R Z4934 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R (R Z646 u69 69) u78 78),Z1845,(R u57 Z2945 57),Z5693⟩,⟨(R u20 Z973 20),(R u71 Z2018 71),Z3386,Z6745⟩,⟨(R u20 Z1193 20),(R u126 (R u110 Z2386 110) 126),Z3725,Z7082⟩⟩,⟨⟨(R u7 Z339 7),Z1736,Z2680,(R (R (R (R Z5018 u14 14) u56 56) u78 78) u120 120)⟩,⟨(R u71 Z745 71),Z1879,(R u121 Z3045 121),(R (R Z5750 u56 56) u120 120)⟩,⟨Z1051,(R (R Z2081 u72 72) u120 120),Z3509,Z6800⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z2454,Z3823,Z7147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16268 ok16268)
