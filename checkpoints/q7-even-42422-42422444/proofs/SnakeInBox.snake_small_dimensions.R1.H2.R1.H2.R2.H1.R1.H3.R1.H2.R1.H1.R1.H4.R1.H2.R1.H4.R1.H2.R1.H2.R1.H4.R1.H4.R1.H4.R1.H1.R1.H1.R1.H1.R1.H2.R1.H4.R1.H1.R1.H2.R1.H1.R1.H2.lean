import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 8265096202707324796972) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874309) (lf 134702523645972) (lf 57729796874309) (lf 57729796874309)) (lf 16040911023)) (node (node (lf 110511187370117) (lf 1144030862041055239) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940892388331929608) (lf 1117018059967332404) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12396644407632502292496) (lf 134703462678598) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249067257)) (node (node (lf 5436219409) (lf 7527172385566955733016) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 8486529204579442917448) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 88520954929289) (lf 1116998268757737512) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624713411) (lf 9150621008329054142554) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 855785095410728998) (lf 7181492323) (lf 7181492323)) (lf 3539285))) (node (node (node (lf 1335429) (lf 116557292929064) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1103472078994309146) (lf 58829979623499) (lf 58829979623499)) (lf 1007715)) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 8043735284817523802176) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972369429) (lf 6125039683181291503624) (lf 48933972369429) (lf 48933972369429)) (lf 3416479)) (node (node (lf 10403111059) (lf 8486457120597125791768) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 8412697194487219961932) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 101164465848332) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 1302683) (lf 1008922871206674472) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 9371981942711529554020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788370084) (lf 101166479114282) (lf 134155788370084) (lf 134155788370084)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 126450682724363) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1008916274136809524) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 134702523777060) (lf 44535388872717) (lf 44535388872717)) (lf 2007269)) (node (node (lf 647185) (lf 864774695634141208) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1026926275271098432) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 828755799051681800) (lf 14967005383) (lf 14967005383)) (lf 3162383)) (node (node (lf 954846693886673028) (lf 9150611964845915668504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114341567) (lf 9372062994310682837068) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195679) (lf 101165136805910) (lf 123710025195679) (lf 123710025195679)) (lf 3440961)) (node (node (lf 120956615032972) (lf 1144037459110920232) (lf 120956615032972) (lf 120956615032972)) (node (lf 125908377182341) (lf 1103478674856214536) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704486) (lf 111063023157322) (lf 130857387704486) (lf 130857387704486)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794660253702) (lf 1035944469373550644) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 134701583630378) (lf 5302214727) (lf 5302214727)) (lf 208915397509212)) (node (node (lf 1433735) (lf 8486276976612030644248) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 74773770665992) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 18143619768341) (lf 109955995041832) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1035944469642133588) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555800609) (lf 747687705076613156) (lf 53332555800609) (lf 53332555800609)) (lf 3244363)) (node (node (lf 14966595743) (lf 1116987273641361452) (lf 14966595743) (lf 14966595743)) (node (lf 15503794375) (lf 134702523580428) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 107759119564868) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 83571943735320) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 9150539918246993887276) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 134700107169812) (lf 57729259970569) (lf 57729259970569)) (lf 17248936113)) (node (node (lf 900799099506311300) (lf 1035947770123173978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 1144040757645852724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 16442523728) (lf 6107603027) (lf 6107603027)) (lf 2105593)) (node (node (lf 10805715081) (lf 8486403077401597247512) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 9371981927318366765128) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253801626) (lf 8191020978444014092300) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247)) (node (node (lf 101715631349909) (lf 1008916274136809512) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161600707) (lf 9372063002007264231514) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 101166210482214) (lf 15504007363) (lf 15504007363)) (lf 3359067))) (node (node (node (lf 1597575) (lf 125353654517800) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1116987273641803820) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1103486372645683226) (lf 113813212455107) (lf 113813212455107)) (lf 811059)) (node (node (lf 9887797121270329483274) (lf 1035953267949748324) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 95119232770189) (lf 954868681233039424) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 6493992579054663139336) (lf 51132995510293) (lf 51132995510293)) (lf 3178761)) (node (node (lf 46732801122323) (lf 8265123213309972791320) (lf 46732801122323) (lf 46732801122323)) (node (lf 1556634) (lf 9371927886321861476428) (lf 1556634) (lf 1556634)) (node (lf 1843421) (lf 6494001592850987663380) (lf 1843421) (lf 1843421)) (lf 3375413)) (node (node (lf 1794203) (lf 1117009263874179112) (lf 1794203) (lf 1794203)) (node (lf 117111747289283) (lf 1117019159479009382) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 101166881767472) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 9329000500) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 1117002666804314164) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249052440094493409292) (lf 1103492970386636836) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 8523800679)) (node (node (lf 647199) (lf 981868287690604568) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1116998268758081600) (lf 7449468967) (lf 7449468967)) (node (lf 14899888326) (lf 891813890416492552) (lf 14899888326) (lf 14899888326)) (lf 3293455)) (node (node (lf 1252013892092182534) (lf 1116976278525526040) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 140200686117023) (lf 981901274113589332) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 738678306798600224) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 2214846487) (lf 1117019159478976552) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 122058139484248) (lf 66527500755045) (lf 66527500755045)) (lf 3539307))) (node (node (node (lf 581639) (lf 1008922874092453972) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 1008926169741606964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (lf 17181868252)) (node (node (lf 1695919) (lf 864774695634239512) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 9371900862525073948744) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691900403601361141784) (lf 999873891047030792) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195163)) (node (node (lf 48930482233367) (lf 123151745187880) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197744817) (lf 1144030862041235540) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600452128) (lf 792723701350400036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490125)) (node (node (lf 12819095703) (lf 9371810775139363586092) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1103492968776024076) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575352874) (lf 909835983359918150) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 83566373568519) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 981879283881033772) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 1103472078725873686) (lf 57730333745161) (lf 57730333745161)) (lf 17181819056)) (node (node (lf 106507) (lf 1117012563415990362) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 7822320312737077985344) (lf 11745452195) (lf 11745452195)) (node (lf 14295916739) (lf 828739306377019400) (lf 14295916739) (lf 14295916739)) (lf 2105537)) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 8043735291414593568844) (lf 12819161239) (lf 12819161239)) (node (lf 6510321755) (lf 720652912099065868) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 828750302635278484) (lf 1117002666804314152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1613893) (lf 9371972933313251541088) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1071957877524906022) (lf 57731139018789) (lf 57731139018789)) (lf 3490139))) (node (node (node (lf 1335443) (lf 139646432772107) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 981890277923356724) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 134702523744288) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007251)) (node (node (lf 13758505101) (lf 1117019160485757030) (lf 13758505101) (lf 13758505101)) (node (lf 96768634470540) (lf 8412697187890150195264) (lf 96768634470540) (lf 96768634470540)) (node (lf 102762974726246480931749908) (lf 738665112659066888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293449)) (node (node (lf 10182981044251920580612) (lf 9371927857734559154200) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 101165002588180) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 14832378011) (lf 1035947767908483112) (lf 14832378011) (lf 14832378011)) (node (lf 125907840344261) (lf 1103458883646619656) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 909834889216999492) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 10000343173) (lf 954873081225707592) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 1008918473160097844) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027404) (lf 134701181108260) (lf 120960038027404) (lf 120960038027404)) (lf 1693419988264583256)) (node (node (lf 1187975) (lf 83569997578264) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8043699260418551283784) (lf 12819243183) (lf 12819243183)) (node (lf 122059885166742) (lf 7305793433487435923464) (lf 122059885166742) (lf 122059885166742)) (lf 3227925)) (node (node (lf 10268893331) (lf 900814488306286632) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 8486511196778003169364) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 909828290536620064) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 4228112411) (lf 1144050653250650152) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 134699302060040) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500754985) (lf 130854232637544) (lf 66527500754985) (lf 66527500754985)) (lf 3342703))) (node (node (node (lf 1630343) (lf 1026937272601968724) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1117012562409111604) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 134705074077790) (lf 16040714443) (lf 16040714443)) (lf 14093884496544902529086)) (node (node (lf 2214731789) (lf 981868287690702872) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132547092496) (lf 981894677043822664) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232909905995) (lf 5903624713299868942348) (lf 52232909905995) (lf 52232909905995)) (lf 3326235)) (node (node (lf 48929945329673) (lf 136347495333928) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231119008) (lf 1008926170412744794) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709958095008) (lf 90166933454884) (lf 123709958095008) (lf 123709958095008)) (lf 3260753)) (node (node (lf 53328528793625) (lf 9150485875051465343020) (lf 53328528793625) (lf 53328528793625)) (node (lf 40136939708425) (lf 134699570495500) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 108858631192646) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911484024225803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 8486511174787770613804) (lf 123708011454617) (lf 123708011454617)) (node (lf 110514207752328) (lf 1103486372377247766) (lf 110514207752328) (lf 110514207752328)) (lf 1007735)) (node (node (lf 1155211) (lf 1026943869403299936) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 9371846814931498893376) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 666607517547266056) (lf 1728659) (lf 1728659)) (lf 3227907)) (node (node (lf 3422773267) (lf 9371864807339775852568) (lf 3422773267) (lf 3422773267)) (node (lf 12349390998) (lf 954875278302806092) (lf 12349390998) (lf 12349390998)) (node (lf 6510321741) (lf 891813890684928012) (lf 6510321741) (lf 6510321741)) (lf 3440941)) (node (node (lf 1269787) (lf 1026932871938015272) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 1117015860944126048) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 91266445082662) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277151))) (node (node (node (lf 1089541) (lf 119855827861556) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 1144019866924613684) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 134700912541728) (lf 1679437) (lf 1679437)) (lf 958565)) (node (node (lf 112711552835717) (lf 136348770959466) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1008911876761583680) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 747672310303211528) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244301)) (node (node (lf 10268876933) (lf 9150593950447406153752) (lf 10268876933) (lf 10268876933)) (node (lf 1432213954964602910) (lf 9150621000632472748108) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 12913288357932668928030) (lf 909808494495481876) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309887)) (node (node (lf 14832377997) (lf 1026943867054456872) (lf 14832377997) (lf 14832377997)) (node (lf 125907571875973) (lf 1103469878763061256) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 107764488405060) (lf 131407143526567) (lf 131407143526567)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 1035937874518523976) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 1144026463994478644) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 101166210834470) (lf 5436465227) (lf 5436465227)) (lf 16712106168)) (node (node (lf 1302667) (lf 7822194189957278826520) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 891787498379329544) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 1253527) (lf 1026915279751708712) (lf 1253527) (lf 1253527)) (node (lf 35738356162593) (lf 8486529211176512684116) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 6494001601647080685604) (lf 53332690051105) (lf 53332690051105)) (lf 3293511)) (node (node (lf 6375858207) (lf 981879282806980652) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1103464381473275916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139051561) (lf 891820485338775620) (lf 57731139051561) (lf 57731139051561)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 1117009263874179079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 123152416636980) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412365) (lf 134703328395332) (lf 53331750412365) (lf 53331750412365)) (lf 140754603065566)) (node (node (lf 3288473609) (lf 83569997676568) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 8486511190180933402696) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 6493920523659648335884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277089)) (node (node (lf 10330573015638421438472) (lf 981890277923356712) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4765294659) (lf 1026940568922259546) (lf 4765294659) (lf 4765294659)) (node (lf 140752589652128) (lf 1071946878650482724) (lf 140752589652128) (lf 140752589652128)) (lf 3391829)) (node (node (lf 53330676293649) (lf 8265060173910305767468) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745223) (lf 1103469879568367636) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 6980042832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 8412670155297269645356) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 1103486372243030036) (lf 44535120437257) (lf 44535120437257)) (lf 17114718415)) (node (node (lf 110511187435657) (lf 1144030862645379156) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 1144039658134208564) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 134703462809670) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105599)) (node (node (lf 9731940489) (lf 7822320290746845429784) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 9150611991234194735176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 7453151215494289850380) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 101715631349911) (lf 918844280247222312) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161584323) (lf 9371981937213971415130) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 882806693175001126) (lf 15504023779) (lf 15504023779)) (lf 3178841))) (node (node (node (lf 1597573) (lf 116557561364520) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 9371972904725949218860) (lf 3422855203) (lf 3422855203)) (node (lf 58829979639883) (lf 1103473178505953306) (lf 58829979639883) (lf 58829979639883)) (lf 1007699)) (node (node (lf 9887652990688889487364) (lf 1117015860944044043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351104630041640972) (lf 8265096213702441074752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51133264076869) (lf 828750301493461000) (lf 51133264076869) (lf 51133264076869)) (lf 3449251)) (node (node (lf 14161240211) (lf 954846691000483864) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 8486484170782192386124) (lf 136352328261784) (lf 136352328261784)) (node (lf 1810651) (lf 76971720179724) (lf 1810651) (lf 1810651)) (lf 3244337)) (node (node (lf 14698143899) (lf 1026937269984591912) (lf 14698143899) (lf 14698143899)) (node (lf 97926681115943860034904068) (lf 1117018059967381604) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099004218327990436) (lf 101166881570864) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 7113965575) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 1026930672914726964) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249052440094493458500) (lf 1103486373316771876) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 2007253)) (node (node (lf 385035) (lf 900803493189976088) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 9150611986836148224064) (lf 4228243499) (lf 4228243499)) (node (lf 14967005335) (lf 828759097586614280) (lf 14967005335) (lf 14967005335)) (lf 3211535)) (node (node (lf 1237015) (lf 9371972893730832941080) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 8265123246295321624660) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 828753601236353050) (lf 15101321423) (lf 15101321423)) (lf 3522881)) (node (node (lf 120957017686156) (lf 1035953265466703912) (lf 120957017686156) (lf 120957017686156)) (node (lf 8412670172896167502018) (lf 134702523547656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008761233574) (lf 111063023288394) (lf 127008761233574) (lf 127008761233574)) (lf 3441003))) (node (node (node (lf 73735) (lf 1144024265575612488) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 116555346772020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 134701583761450) (lf 6375989323) (lf 6375989323)) (lf 2105589)) (node (node (lf 1695879) (lf 774702705905336344) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 8486457146985404858440) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769369) (lf 999873890375893000) (lf 66526963769369) (lf 66526963769369)) (lf 3408153)) (node (node (lf 13745439023113) (lf 112155286732840) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 9150621005030519259220) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 8781397866791225835556) (lf 53332287299617) (lf 53332287299617)) (lf 3342667)) (node (node (lf 10671579287) (lf 1144008871808237612) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 1103486371706159116) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1071964470836396100) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 83565568262155) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 9371900847131911159852) (lf 12953329817) (lf 12953329817)) (node (lf 57730333810761) (lf 134700107235348) (lf 57730333810761) (lf 57730333810761)) (lf 2097390)) (node (node (lf 900803497552822404) (lf 1035947767908483083) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994736874783047434250) (lf 136347495776308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107586627) (lf 16442523736) (lf 6107586627) (lf 6107586627)) (lf 17249018081)) (node (node (lf 11879456905) (lf 900803495471939608) (lf 11879456905) (lf 11879456905)) (node (lf 12819308711) (lf 1117002666804592712) (lf 12819308711) (lf 12819308711)) (node (lf 990912328639266970) (lf 666609717644263436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408169)) (node (node (lf 101715094446217) (lf 1026930672914726952) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 101166210547750) (lf 15504007331) (lf 15504007331)) (lf 3391835))) (node (node (node (lf 1204363) (lf 126450682626059) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 1144008871808679980) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1103472079396962336) (lf 120410416455883) (lf 120410416455883)) (lf 679987)) (node (node (lf 9887797121270128132100) (lf 1117018060974129252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 9150539929242110165056) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 828752500516749320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3211529)) (node (node (lf 29138736029701) (lf 8412697165899917639704) (lf 29138736029701) (lf 29138736029701)) (node (lf 12752076954) (lf 8412724216084984234060) (lf 12752076954) (lf 12752076954)) (node (lf 14832804045) (lf 828753600833699860) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 14698111123) (lf 1144030862041055272) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 1144040757645885542) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 104465953390654) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 1144024264971190324) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 134701180911652) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 647215) (lf 1008889885857480728) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1144019866924957760) (lf 7449600047) (lf 7449600047)) (node (lf 14899888278) (lf 101164197281800) (lf 14899888278) (lf 14899888278)) (lf 3326223)) (node (node (lf 1252017190694215686) (lf 1143997876692402200) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1564847) (lf 9150566961834990714964) (lf 1564847) (lf 1564847)) (node (lf 17114587355) (lf 828753601639006240) (lf 17114587355) (lf 17114587355)) (lf 3227973)) (node (node (lf 4228128799) (lf 1144040757645852712) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 134699301863432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 12348883032) (lf 57731273498697) (lf 57731273498697)) (lf 3260783))) (node (node (node (lf 1122439) (lf 1026937269984591879) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 1026940568519524404) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 134703731900490) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 7600842271574581133446) (lf 900803493190074392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 8265123239698251857992) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 1071931485487693832) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 48929945346057) (lf 125351036878888) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744801) (lf 9372062998708729348180) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944727638820388896) (lf 101166076461092) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178833)) (node (node (lf 14966579351) (lf 8043681230626878980140) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 134699570298892) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207350703931434) (lf 8781560015069509140550) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 83571943833624) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 9150566939844758159404) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 1103473178237517846) (lf 110514274869385) (lf 110514274869385)) (lf 2097328)) (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (lf 17248821441)) (node (node (lf 1543675923) (lf 8412634115505134338072) (lf 1543675923) (lf 1543675923)) (node (lf 104465954029718) (lf 8265096220299510841420) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869909) (lf 828753600296828940) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 828746454143238280) (lf 1144024264971190312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042021443) (lf 1035951066711900256) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604255219359170628) (lf 7453376409769309945894) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539291))) (node (node (node (lf 1597587) (lf 1008900883591462956) (lf 1597587) (lf 1597587)) (node (lf 1017906985415508131) (lf 1008911876090232884) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 981897982156300426) (lf 1103486373048336416) (lf 981897982156300426) (lf 981897982156300426)) (lf 1859795)) (node (node (lf 112711552868493) (lf 1117019159478976523) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 981890278997311552) (lf 95119165653132) (lf 95119165653132)) (node (lf 102762974726248130400518164) (lf 8781388844198808289288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326217)) (node (node (lf 10268876947) (lf 8412724187497681911832) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956079) (lf 9371954907919625748556) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 101165002719252) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 10403094669) (lf 119853881704488) (lf 10403094669) (lf 10403094669)) (node (lf 112713432342661) (lf 1103463281693196296) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 107764488208452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 11074084997) (lf 1008916274136809479) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1026932871938015284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 1103512761596231716) (lf 990904631520952460) (lf 990904631520952460)) (lf 1693419988130267224)) (node (node (lf 1302673) (lf 1116976278524985368) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8265060189303468556360) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 882780299124572168) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 10268893331) (lf 918828887084204072) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 1008922871877861460) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 101165807829024) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 6375596059) (lf 900814488306352172) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 666609718516678668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 882809986475393086) (lf 57731273269289) (lf 57731273269289)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1035944469373550603) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 1144034160575987764) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 16443179112) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902398014)) (node (node (lf 3288473613) (lf 1008889885857579032) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 9150566955237920948296) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 48930482233353) (lf 139646432870440) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231053472) (lf 9150593986731289870426) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564941984) (lf 999889283538681892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293521)) (node (node (lf 53330676293663) (lf 9371846803936382615596) (lf 53330676293663) (lf 53330676293663)) (node (lf 48933703852103) (lf 1103512759985618956) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 999910174259544138) (lf 69826438324303) (lf 69826438324303)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 1008900881645305900) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490503816) (lf 134700241453078) (lf 13490503816) (lf 13490503816)) (lf 974947)) (node (node (lf 1269899) (lf 1026943869671735392) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 8043699256020504772672) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 666607518621007880) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 12752044182) (lf 9150539935839179931724) (lf 12752044182) (lf 12752044182)) (node (lf 6241820749) (lf 909828289194442764) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 1270031589404983306) (lf 1117004865827602472) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55531042086981) (lf 1144037459111002208) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604255219358924836) (lf 999890383721447462) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3293535))) (node (node (node (lf 872488965) (lf 123154362794036) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 918844280247222324) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 134700912672800) (lf 44535388921925) (lf 44535388921925)) (lf 958549)) (node (node (lf 13758734477) (lf 1144050654123114616) (lf 13758734477) (lf 13758734477)) (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 8191102041038283653128) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260685)) (node (node (lf 14295441557) (lf 9371954879332323426328) (lf 14295441557) (lf 14295441557)) (node (lf 1581247) (lf 9371981929517390020684) (lf 1581247) (lf 1581247)) (node (lf 15101321435) (lf 828750302432985110) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 87971266199692) (lf 1035951066443415592) (lf 87971266199692) (lf 87971266199692)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 108863999901766) (lf 127008828350631) (lf 127008828350631)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 1035937872303685643) (lf 13221601413) (lf 13221601413)) (node (lf 10846892702916925472774) (lf 981901273039798324) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 134701315194918) (lf 5436465223) (lf 5436465223)) (lf 1040507)) (node (node (lf 1433739) (lf 8043555118842196099096) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 9371864833728054919240) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 891787498916200456) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 1237139) (lf 94565113888808) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 1026937270387376212) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 828753601907441700) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 10805829787) (lf 1008900880973856812) (lf 10805829787) (lf 10805829787)) (node (lf 13490512067) (lf 1103469879031496716) (lf 13490512067) (lf 13490512067)) (node (lf 66527500509225) (lf 107758045757508) (lf 66527500509225) (lf 66527500509225)) (lf 3375481))) (node (node (node (lf 79791760605869319544422404) (lf 1117009264881107028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 1117015860944044084) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 134703328460868) (lf 53331750395977) (lf 53331750395977)) (lf 140754603065534)) (node (node (lf 5435957257) (lf 1116976278525083672) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1008916274808094792) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 828743704692031500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326241)) (node (node (lf 88520954929301) (lf 1008911876090232872) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 9150612001129799385178) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 828755801064947750) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 10625612834976808763408) (lf 9150503889449974857772) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964745) (lf 1103472078591655956) (lf 48933166964745) (lf 48933166964745)) (lf 13503584176538181550126) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 8486457131592242069548) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745221) (lf 1103489670777962516) (lf 57730333745221) (lf 57730333745221)) (lf 17114718383)) (node (node (lf 684626317392527492) (lf 1144030862041055243) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58826892337187) (lf 126450951569460) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632368042000) (lf 134703731114058) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17249067233)) (node (node (lf 10805715085) (lf 8265042148516679974936) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 9371972920119112007752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867210) (lf 666609716033650700) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 101715094462601) (lf 954873077803057192) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 1117012562409242714) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 3227993))) (node (node (node (lf 1204359) (lf 123151745089543) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1103475377529241626) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007667)) (node (node (lf 9887797105876965343236) (lf 1117015862219309152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 8412670166292385923136) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 720650714149552136) (lf 51133264076821) (lf 51133264076821)) (lf 3514795)) (node (node (lf 945840594210685075) (lf 9150539907251877609496) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819194011) (lf 981896876067078220) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 828744804740546580) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 1269907) (lf 1035944469373550632) (lf 1269907) (lf 1269907)) (node (lf 117111478853827) (lf 1144039658134257764) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788124324) (lf 101166881636400) (lf 134155788124324) (lf 134155788124324)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 9060565044) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1035937872303685684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344237589254090412032012) (lf 1103489671851704356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523817079)) (node (node (lf 647179) (lf 918817891967893528) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 9371972915721065496640) (lf 7449468971) (lf 7449468971)) (node (lf 14161600663) (lf 792708308187611144) (lf 14161600663) (lf 14161600663)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 9150620972045170425880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 8412697198885266473044) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 101165405372442) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 1302559) (lf 1117018059967332392) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1103486371437723656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387475110) (lf 12348751952) (lf 130857387475110) (lf 130857387475110)) (lf 3457387))) (node (node (node (lf 188423) (lf 1035940071326973963) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1117009263874179124) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 134701986414640) (lf 7449731147) (lf 7449731147)) (lf 2105565)) (node (node (lf 1433759) (lf 9150359763266782461976) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 954873079279550536) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 74773770731528) (lf 66526426767385) (lf 66526426767385)) (lf 3490073)) (node (node (lf 48929945346069) (lf 116553870114856) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 9371981933915436531796) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 828759099465662500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 12819095707) (lf 8043645201829859950636) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 1103489670241091596) (lf 15503843527) (lf 15503843527)) (node (lf 13355992209000575549514) (lf 909835981749305414) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 83572212170776) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 8265123224305089069100) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852041) (lf 134700107366420) (lf 48933703852041) (lf 48933703852041)) (lf 17181819056)) (node (node (lf 900803498022609030) (lf 1035947770391609434) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745468587) (lf 139646433312820) (lf 11745468587) (lf 11745468587)) (node (lf 1745107) (lf 8255242328) (lf 1745107) (lf 1745107)) (lf 17249018049)) (node (node (lf 11879587985) (lf 9150485864056349065240) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 1144024264971468872) (lf 12819308695) (lf 12819308695)) (node (lf 999919527894007962) (lf 8781316788803793485836) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457321)) (node (node (lf 101715631349897) (lf 1035937872303685672) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161633475) (lf 1026943867457142880) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 999900283486847014) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440987))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 9372062976718496792620) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1103473178908606496) (lf 120410282221763) (lf 120410282221763)) (lf 111830139851395718072385586)) (node (node (lf 112709673787525) (lf 1117018061242564708) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768634470564) (lf 9371900858127027437632) (lf 96768634470564) (lf 96768634470564)) (node (lf 102762974726248130400632852) (lf 738665111048454152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227913)) (node (node (lf 46732801155093) (lf 981868288764755992) (lf 46732801155093) (lf 46732801155093)) (node (lf 1392794) (lf 8486511192379956658252) (lf 1392794) (lf 1392794)) (node (lf 1810645) (lf 747678908983590932) (lf 1810645) (lf 1810645)) (lf 3424565)) (node (node (lf 10805797013) (lf 1008926169741606952) (lf 10805797013) (lf 10805797013)) (node (lf 125908377182403) (lf 9372063008604333998182) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 104465953521726) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 4630814725) (lf 1035933474257109003) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 954875276826345524) (lf 94569074278532) (lf 94569074278532)) (node (lf 120960038027460) (lf 134701180977188) (lf 120960038027460) (lf 120960038027460)) (lf 13872496543863466164312)) (node (node (lf 81605370723245044590002182) (lf 1026904284635398168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 9372062987713613070400) (lf 11879702699) (lf 11879702699)) (node (lf 14094483606) (lf 101164197412872) (lf 14094483606) (lf 14094483606)) (lf 3178773)) (node (node (lf 1252017190627065862) (lf 9372062965723380514840) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1564831) (lf 9371927890719907987540) (lf 1564831) (lf 1564831)) (node (lf 14967070879) (lf 747685506053357600) (lf 14967070879) (lf 14967070879)) (lf 3260741)) (node (node (lf 6375612447) (lf 136347495776296) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 134699301928968) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498665) (lf 130854232637528) (lf 57731273498665) (lf 57731273498665)) (lf 3285391))) (node (node (node (lf 1237127) (lf 1026937272333533268) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 1035947767908483124) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 16443179088) (lf 13893198023) (lf 13893198023)) (lf 69826438225983)) (node (node (lf 1187857) (lf 918817891967991832) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8412697192288196706376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 5534689831825006821388) (lf 52233044189259) (lf 52233044189259)) (lf 3277083)) (node (node (lf 18143619751945) (lf 126450682724392) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 8412724223781565628506) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 855774095059959844) (lf 123710025212065) (lf 123710025212065)) (lf 3211601)) (node (node (lf 14966841503) (lf 8265042159511796252716) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 134699570364428) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176132714901618730) (lf 108857557385286) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 83572212269080) (lf 548883) (lf 548883)) (node (lf 106113677861009) (lf 9371927868729675431980) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490503876) (lf 1103475377260806166) (lf 13490503876) (lf 13490503876)) (lf 958563)) (node (node (lf 352267) (lf 1144034161180262490) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8486403099391829803072) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259)) (lf 3187075)) (node (node (lf 1812111379) (lf 8486421091800106762264) (lf 1812111379) (lf 1812111379)) (node (lf 12752191654) (lf 8412670172889455689804) (lf 12752191654) (lf 12752191654)) (node (lf 6241869901) (lf 828755799320117260) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 828750302635278472) (lf 954875276826345512) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 46734412161093) (lf 9150621011627589025888) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604255219359170596) (lf 909818391173873702) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3162463))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 105560230330420) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1103489671583268896) (lf 981896882577490058) (lf 981896882577490058)) (lf 16376414418)) (node (node (lf 11610988677) (lf 1117019160754192486) (lf 11610988677) (lf 11610988677)) (node (lf 96768634421388) (lf 9150566950839874437184) (lf 96768634421388) (lf 96768634421388)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (lf 3178765)) (node (node (lf 117108257235091) (lf 8486511163792654336024) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 9150611993433217990732) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 891794095985967124) (lf 69825498701855) (lf 69825498701855)) (lf 3162431)) (node (node (lf 14832328845) (lf 1117012562409111592) (lf 14832328845) (lf 14832328845)) (node (lf 125908377215173) (lf 1103464381204840456) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 107764488273988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 13221568645) (lf 1008916276754251848) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642884) (lf 112157300195380) (lf 125355869642884) (lf 125355869642884)) (node (lf 120960037978252) (lf 101166210785318) (lf 120960037978252) (lf 120960037978252)) (lf 17181909236)) (node (node (lf 1433745) (lf 1143997876691861528) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8412634141893413404744) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 882780299661443080) (lf 66526963769429) (lf 66526963769429)) (lf 3326229)) (node (node (lf 10671562903) (lf 954857684640038952) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 9150593983432754987092) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 101165807894560) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 4228112407) (lf 918828887084269612) (lf 4228112407) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 1103463281961631756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 891820483728162884) (lf 66527500738633) (lf 66527500738633)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 116555346771975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1026943867054456884) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 134702925807678) (lf 16040714439) (lf 16040714439)) (lf 14093884496544365527102)) (node (node (lf 5435957261) (lf 1026904284635496472) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 9371927884122838220872) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 6124985642184786214924) (lf 50033349713947) (lf 50033349713947)) (lf 3211553)) (node (node (lf 10330573015638421454868) (lf 900825483422728232) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027619828400288) (lf 9371954915616207143002) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564941984) (lf 1071946878650351652) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342673)) (node (node (lf 53328528744465) (lf 7822338316140471222316) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874311) (lf 1103464382010146836) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324271) (lf 111057654448202) (lf 69826438324271) (lf 69826438324271)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 1116976279800709144) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 13490487432) (lf 134700241584150) (lf 13490487432) (lf 13490487432)) (lf 974931)) (node (node (lf 1400971) (lf 1035951066443415563) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8265060184905422045248) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 9371900864724097204300) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 101164465651724) (lf 15101305051) (lf 15101305051)) (lf 3522861)) (node (node (lf 10404368998033136959498) (lf 1144026463994478632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021381) (lf 9372063005305799114848) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 1071947978162110502) (lf 125909316706469) (lf 125909316706469)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 123154631229492) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 954873077803057204) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1103473179177041956) (lf 44535388921869) (lf 44535388921869)) (lf 958517)) (node (node (lf 7527046280383705464964) (lf 774702701744554008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 9371954901322555981888) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 747672311913824264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 117108257235077) (lf 8486529178191163850776) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575599) (lf 1117004865827848268) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 7453205264187376533526) (lf 123710025195727) (lf 123710025195727)) (lf 3375425)) (node (node (lf 120957017735316) (lf 123152416636968) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111747289221) (lf 1103473177297993736) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 108864000032838) (lf 131407143297191) (lf 131407143297191)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 109960223342664) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008922871206674484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 134701315325990) (lf 6376005711) (lf 6376005711)) (lf 1007723)) (node (node (lf 1695883) (lf 8264916047727113371672) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 8043735289215570313288) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 891787499989942280) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 1302679) (lf 1116987273641295912) (lf 1302679) (lf 1302679)) (node (lf 175926223028256) (lf 9150611997831264501844) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 747687703466000420) (lf 53332690018337) (lf 53332690018337)) (lf 3162443)) (node (node (lf 10805829783) (lf 1035922479140732972) (lf 10805829783) (lf 10805829783)) (node (lf 13893181639) (lf 1103472078054785036) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 107759119499332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408249))) (node (node (node (lf 79791760605869320014209030) (lf 1117009263874179083) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 1144037459110920244) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553310987325458780586000) (lf 134703328591940) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140754602934462)) (node (node (lf 3288604689) (lf 1143997876691959832) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 9150593976835685220424) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 7010429357724455305228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178789)) (node (node (lf 84122774184073) (lf 1026926274868150312) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 9371972930014716657754) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 10625756950164884619280) (lf 9371864818334892130348) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259986953) (lf 1103473178103300116) (lf 57729259986953) (lf 57729259986953)) (lf 17114718439) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 954857686116761644) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166948361) (lf 1103490770289606676) (lf 48933166948361) (lf 48933166948361)) (lf 1144045712428351662)) (node (node (lf 7379382255801213173892) (lf 1026940570868416602) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 1117019159478976564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 16442392656) (lf 1728595) (lf 1728595)) (lf 17249067201)) (node (node (lf 11879456909) (lf 8412616101106624823320) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 9150620998433449492552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867162) (lf 666609716570521612) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 88520954912905) (lf 981894675969933352) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624729795) (lf 1144034160576118874) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 1335431) (lf 123154362794024) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 9371981911925203976236) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 134702523695130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091)) (node (node (lf 81000834017446539126980612) (lf 1035953265466703883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8486457142587358347328) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 6125057697579801018376) (lf 48933972254741) (lf 48933972254741)) (lf 3383707)) (node (node (lf 1220629) (lf 9371900836136794882072) (lf 1220629) (lf 1220629)) (node (lf 1556650) (lf 9150566957436944203852) (lf 1556650) (lf 1556650)) (node (lf 15101305037) (lf 738671708655091732) (lf 15101305037) (lf 15101305037)) (lf 3326257)) (node (node (lf 14698111123) (lf 116555346772008) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 9372063007504822370404) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 999900284157935664) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 7113965579) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 109958276907060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052438445024641036) (lf 1103490771363348516) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8121147495)) (node (node (lf 385055) (lf 954846689523728408) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 882806691161735176) (lf 14966907031) (lf 14966907031)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 9371981900930087698456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117039) (lf 8486484175180238897236) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321375) (lf 6125057710773940551712) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 2214846491) (lf 1144039658134208552) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 1103489669972656136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 12348883024) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539))) (node (node (node (lf 319495) (lf 1008922873824018516) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1144030862041055284) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 134702926594110) (lf 6375989319) (lf 6375989319)) (lf 2007261)) (node (node (lf 1695903) (lf 9371720692151699734552) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 9150539933640156676168) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691792317210304249880) (lf 1071931485487562760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162395)) (node (node (lf 18143619768329) (lf 119852807651368) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 1117009263874359380) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 8191147092427720228900) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457357)) (node (node (lf 14966579355) (lf 8486367059599694495788) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 1103490769752735756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000575549482) (lf 8191264204709729747014) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 774702707851493400) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8486484153190006341676) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 1103469879702585366) (lf 57729796874249) (lf 57729796874249)) (lf 1949872)) (node (node (lf 1138699) (lf 119853881704459) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1144050653250650164) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (lf 2105569)) (node (node (lf 792721505079361672) (lf 9371846792941266337816) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416508055) (lf 9372062992111659581512) (lf 12416508055) (lf 12416508055)) (node (lf 1810525) (lf 828750301761896460) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 720660063086346376) (lf 109958276907048) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 101166210678822) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 1597579) (lf 136348770959400) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 954868679756480564) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1103475377931894816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007267)) (node (node (lf 11611021453) (lf 126450951569419) (lf 11611021453) (lf 11611021453)) (node (lf 792728653582860428) (lf 8265123235300205346880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 8191093033839028895752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3260681)) (node (node (lf 10182836929063844724740) (lf 9150566928849641881624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12752076954) (lf 1008918473831350348) (lf 12752076954) (lf 12752076954)) (node (lf 1810637) (lf 792714905257377812) (lf 1810637) (lf 1810637)) (lf 3473717)) (node (node (lf 10805797005) (lf 1026940568519524392) (lf 10805797005) (lf 10805797005)) (node (lf 117111747322053) (lf 1144050653250650218) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 891820490707484740) (lf 65428391780423) (lf 65428391780423)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 918844284206678088) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 981896874993221684) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713499443340) (lf 1103503965503078436) (lf 112713499443340) (lf 112713499443340)) (lf 1693419988264583272)) (node (node (lf 1187979) (lf 1035911484024356888) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7822338331533634011208) (lf 11879702695) (lf 11879702695)) (node (lf 14899789974) (lf 855758701897170952) (lf 14899789974) (lf 14899789974)) (lf 3195157)) (node (node (lf 87421443301523) (lf 94561490010152) (lf 87421443301523) (lf 87421443301523)) (node (lf 2089151) (lf 8412724220483030745172) (lf 2089151) (lf 2089151)) (node (lf 17114587343) (lf 828759099197227040) (lf 17114587343) (lf 17114587343)) (lf 3342661)) (node (node (lf 2080595991) (lf 139646433312808) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1103503963624030216) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 122058139566174) (lf 66527500755017) (lf 66527500755017)) (lf 3309935))) (node (node (node (lf 1368199) (lf 1026937269984591883) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 119853881704500) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 16443179096) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902529118)) (node (node (lf 1140957193) (lf 954846689523826712) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 8486484168583169130568) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398212635) (lf 5682263784414951669772) (lf 51133398212635) (lf 51133398212635)) (lf 3293467)) (node (node (lf 48930482233365) (lf 7113965608) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 8486511200076538052698) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589668572) (lf 8191264186018032074788) (lf 140752589668572) (lf 140752589668572)) (lf 3244369)) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1103503963892465676) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 108858631127110) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 900803497418096664) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 8412724198492798189612) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514207752328) (lf 134702523662358) (lf 110514207752328) (lf 110514207752328)) (lf 958547)) (node (node (lf 614411) (lf 1144034161448697946) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 9150485886046581620800) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (lf 3195139)) (node (node (lf 1812127763) (lf 9150503878454858579992) (lf 1812127763) (lf 1812127763)) (node (lf 12752191638) (lf 8486457149184428113996) (lf 12752191638) (lf 12752191638)) (node (lf 6510321749) (lf 882806691430170636) (lf 6510321749) (lf 6510321749)) (lf 3391789)) (node (node (lf 828750302635262088) (lf 1008918473160097832) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55530505183301) (lf 9371981940512506298464) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678058756990325784612) (lf 8781559997477323096102) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244383))) (node (node (node (lf 7158066364012550996100) (lf 109960223064116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 1116998268757737524) (lf 55528088969251) (lf 55528088969251)) (node (lf 981897982089117834) (lf 134700912476192) (lf 981897982089117834) (lf 981897982089117834)) (lf 991349)) (node (node (lf 13758472325) (lf 1144040757645852683) (lf 13758472325) (lf 13758472325)) (node (lf 1433647) (lf 8412724209487914467392) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 828753600028393480) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195149)) (node (node (lf 14295408787) (lf 1008889886529028120) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719620923834398) (lf 9371972922318135263308) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913153249393756454942) (lf 909808493958610964) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 10805747853) (lf 1144034160575987752) (lf 10805747853) (lf 10805747853)) (node (lf 117111478853765) (lf 1103466580228128776) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 999906881764573252) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 1026930675263766600) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1117004865827602484) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (lf 140754200461496)) (node (node (lf 1695889) (lf 774702702281457688) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8486421118188385828936) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 882780300735184904) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 10671562903) (lf 1008900880973791272) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 9371954912317672259668) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 101165808025632) (lf 53332690051161) (lf 53332690051161)) (lf 3260743)) (node (node (lf 6375596055) (lf 954857684640104492) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 666609718919331852) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738601) (lf 891820484265033796) (lf 66527500738601) (lf 66527500738601)) (lf 3424627))) (node (node (node (lf 79791760533807327459983364) (lf 116555346771979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 1035951066443415604) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 134702925938750) (lf 16040845519) (lf 16040845519)) (lf 140203773386943)) (node (node (lf 2214731785) (lf 1035911484024455192) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 8412724213885960978504) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357961290) (lf 6272559594774731063308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244321)) (node (node (lf 10330573015638421454856) (lf 954868679756480552) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1597507) (lf 8486529214475047567450) (lf 1597507) (lf 1597507)) (node (lf 140752589668512) (lf 999889284209819684) (lf 140752589668512) (lf 140752589668512)) (lf 3375445)) (node (node (lf 53330676293657) (lf 8043699245025388494892) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 1103466581033435156) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 1071967769371410506) (lf 69826438291503) (lf 69826438291503)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1103469879971020826) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 1663115) (lf 123154362876000) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 9150503900445091135552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 6051252706886319079432) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 14161191059) (lf 8412670144302153367576) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 8265123241897275113548) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 101164465717260) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 10671579283) (lf 981901273039798312) (lf 10671579283) (lf 10671579283)) (node (lf 97926090784102505085681668) (lf 9150621013826612281444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155788370116) (lf 101166478983210) (lf 134155788370116) (lf 134155788370116)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 125353386082356) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 981894675969933364) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1103475378200330276) (lf 42336231399437) (lf 42336231399437)) (lf 2040053)) (node (node (lf 253969) (lf 83566373699608) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8486529200181396406336) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 8781397851398063046664) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326221)) (node (node (lf 14295408773) (lf 1026904285038542872) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 1144026463994724428) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 828753600967917590) (lf 140202833862875) (lf 140202833862875)) (lf 3408193)) (node (node (lf 120957017735308) (lf 1117015860944044072) (lf 120957017735308) (lf 120957017735308)) (node (lf 125907840311429) (lf 1103475376321282056) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704518) (lf 111063023091786) (lf 130857387704518) (lf 130857387704518)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 1117002667811340360) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 1026937269984591924) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449747535) (lf 134702523826218) (lf 7449747535) (lf 7449747535)) (lf 1007707)) (node (node (lf 1302663) (lf 8412490000317058220056) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 8265096218100487585864) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 74772696924168) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 1253401) (lf 1144008871808172072) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 9371972926716181774420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 8191102056431446442020) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 12819112095) (lf 94565113954348) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 1103473177566429196) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757367775272) (lf 999906875724726340) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 1117009265149542484) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940892388331929636) (lf 125351439925300) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396576851988690042896) (lf 134703462613062) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140203706269886)) (node (node (lf 5436088337) (lf 9150449835259330035736) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 9371954905720602493000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 101715094462613) (lf 1035933474257109032) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 1035947768177016922) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 792724800862027814) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 87046201075363972919787536) (lf 8043735273822407524396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 1103475377126588436) (lf 48933703852101) (lf 48933703852101)) (lf 16040911055) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p32871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f2044c06b0111195e31f86569c3b014c70e4f4f80da013c7604eeb9dd601d2797c0931e5d1c6e3e9871a9e9b1a3c3094f4b8d1e15ba0fdc0fd03f53b860e880671dc13d262a98f47892a142a7a2ceb50e731e7439c47638e761d8a7a1c0531c81021602880848dcf1fa43734145822605840a24f4180660f2a79fc23f1c153cf60ee80ea9e7700d41e54f39844e094279bc15102493ae61f084cc8d8f0fd475c40cd819a1b1c3e687990a6d3cd616c860689eb01ac029808889df13d42778e0c9e671b1c0664f3180a63882797c115033502160be80848da71f343694e9580c603340318e9483f70d640fd4f2d88ea1342789c7510d511b060668f130d813a1e1608e869e5705cc0fe475f8fd61d7a794c09d059a03aa219c09f08653c9e03180cd0d821fa43548079000e0952792c2fb01d510de04f84369e471dac2414f2180de0b3c0754f1f880611f278ec1d10126045c34d4f1b8076029a364c0cd0d921e743e785fa9e2f1164031837d1e2d3c660318f1787ee0f4a78ac0af05691b1636280cc9e271fa43b5847e9e23018c1fb83d68d8b1b1435680788d971b2c0664f0f8cda0ce20a3c06302ce051a786c55f1c353c2e356876e9e131b04066425584aa0972783c06304da00fc03a4f0580c6010420480769e070d641774f018abe120a77fc66d0bf53a4e05d82b28e0f018c75a879d0e0e096c00980071d253ad603186b10dbe3ad277ec06302ce052a39bc7cd0e6d3bee36d86ea8e2b1e7438a4ef985a6181a3a5c7d90e953bde12782511deb08a4158475b8e761d6a779c05905523bc6114824c8d871b0c0664e9f819a3a7c0cd4e1b819a120c70d86c09ddf0b4c3054eed820e0bfa775cebd03f53ba617c82b09dbb059c76e4ee783120c8a772c06301de028c03b8ee38d5a1ae2770c11702890a1e04a82869d9718dc7654edf85ce0d8276ec06301ee07240fd81451db71b6c37b4ed98eea1cec35f4ed78e2a1e7435e4ed5820e0aac17f4ed38fbe1d02768c05903813b3e3278ecd8cc21f743f887ee8e1b1f4c386437184160dc2328c6370912137428986508d4b1a943bf47a58f4a159a765c6450c9d1e2e3f8878a9d9317bc2e04ec78bde18323efc7e10fbd3b1636480cc8ef31fc43bc46a18d421982761c5c91c151fee3fe87fb1cd53b06084818101093afe23b85528e1f1fa438747038fb21c0a75ec6f70d5b1f643564eb780ca051a390c16703f51a6e032869a8e231c4439082ea9c77014471d46b78fd61ada742ce8505d5383631686611c1a1f52339c6a70ce53abe31b86a71cd51c063f587108d3f019c75b46958e021c1c34a869f0d521d647574ebb8d8a0332757ceaf00f13ae606683d30d8a1d563ec87549d6f089412e4eb580ea00140a247218fd61c82759ceb301991b6e3ec86da9d671b6c3ec86c48d370334362869b0db60532758c2ed0e4b1a7c3924eaf80120f4a36bc7e90dad3a660328e989d5b019401f80f702ce3aae03a8e83819a3a0c35446ed8f9a1bb2747ce8f0e013aa60e781449d4f0b6c18c4ea58fd21c02751c06b01091ba63f586e88ea31fa43a84ea1819a1b1434d875507a13a7e37487eb0d853a7637981fc9d37034c17f4e99822e3a5e0668e958d8a1a6c36d81468dbb1b743e687049d27051403a8e918dae3a3e3f486a89d1b1bd4367c7eb0d9d38b604f8e2c9d171a7c3834e898ffe1f063f887c084ab1c1c066869f0d91093e127802104a93a1e112825a9d0b033438f8e838fd21b02045c06b01153a06700864c9cff192433886a78ff61a9c3f6c7ed0cc1380e3228e029cfb1a0c2fe867a9cf70c7473cc159062d39de32183af0a5612da73ac22f0c6939362978e4c8ca312b43bf86510d4b1a943f24e738c8619a2738c159063139be05884549cdb191c2e7864c9cd7191472e4e698fba1cae3f8872a8d471f7c351874106b53986170835a8ad319842b48e610fdd0c7e31f868d063e195a32ac63f0d121952733ce2f006d39960fb835c9cc715943bc8e618fe21e8a72fc643091a14b409d84b89cbb196c3394e318a5a19a2396c3050cc238c43964e5b8c6e19423ebc7d70c591dee3f0877a8dcb1a9437247778eee1e263fe87889cb3043417f4e578c7e195272ac7e10e59394e17e82f701d5394629780b1042206fa727c23105b20a4a726c20f016206fa725c2d505251e963ef87e10f49167e320859e9c93007c01983c49c8f08a41964e4586520cb4721c09d04520b5c1494e4180d6042c0424e19870e386271fc09f08da0e1c21b4e3d9c7a337c1fa8cda9c7b337467083f919b11cd63f4873499bb102c1f98cdc9c7701ac0848187010d000600480050002116c1f983d1028e38e63ab8e378f9a1b7271ac0dd01c600da719c6610f5e38c63f087f29c5f08ac31a4e2d88de10da715c60b0c260b4c714c47701d5389e29384509c4b18cc2654e238a6615a2710c10900d6063404247958fd21e5270fc52708a93876035810b0111386e3f4876a9c33027c236842e9bf719841ad87ef0fe21cfa350c7f30d461cb43f786a10fba37ea70bc6311c2b14bc3344e138a2a197c2108e1189ee383e33087891c1b1ff43f64e0b8c6e193c2ca8e098fba1eb63f887ac9c0f197c28a842109f9381628884f89c07193c3388e018fb637fe3fe87fa8927124424980369bfb18dc6fdc6510c3e0c0a326c6370c99) (ReplayFast.packedGroup 6 0x15142f44f2585ea3c922f4c679203a1e3c3e285e8a04b18c43344ff98a263fe2811c1a90a0d406e30286032035408630280eaa03f3b4c1ae501d9ce622742a286790c06181480a8807011e406e2b990198422081407550178f8a1f5280ac093012e143c28e852511163fe4439500d86620d72739d00d0a1e145c7398872a01b22bc32e8093012e025480690150fe61fb43c887bf0bd6189c27e8523111540560498097012a18ec30a861710e617ac28f87c711161e4427e500da01a22bc32e87ed0f7e401c45390138c8219a2808c6610c32396a807cecd0c99403631e8840a0170b64804c2290525401e04b80951ff940163ef87c2a0073b3472d50018f1a3ffe3ef8e5a8bd3025c04a85ef0bd13ff62bf85ea8bd317a44574ffb8d2619a27fcc48909f93fde03387590eaa3a2c75d800f04b93fd604b84650eb93fce04c810501d53fc600f824c9fdf14842854e1f886610dc1c08e1e9fdb01741284feb8d6e1d4a7f4c3d31fcf3c4c03c4fe58086019407880a3028a3f8e36b86b49fc319041284fdf808203e413e840900f13f7629481c29fb701041f883d31fb33c4c03b4fd78a923f5624a85049fa716a42fc45778aee19942b8436985a20bfc1b486689fa318d471780370b0a094a6f9c1d51d6d379e07a80470882029a388c2970e2137966f3845d08ce37926f3cdf308b6379a7e7c5b70c693f367a881ba9f971a2c334438b87160e2431a4fc98eb60f4274fc09505863a7a747c3fd0b5a01ec747825c9dc33b8436e825a9f8f3d541e24fc5828214b40df4fc3891a12da7e0c65506453efe30186789f7b0b44086836705fd3eee24484f69f73391c1284fb7843e3c1c747825a9f6b11743ae4fb380da07a40754fb18d0a151433e4faf8076100c22080771f5b3b8c0524fab881a01dc7d4c6b30eea120a7d3c10b1eef01447bb4fa58db6052a7d1c2d305fd3e8622f86c09e7b01b479e4f9f8d0e19ea7cec1d103353e6e19f80ea9f33013c168810b05563b5405e83691c293e5e0f68e289f2b123473b4f938ac611f27c8c37907a13e3e2d383e69f1b3d541e44f8b8a3619827c4c25d002e0f4a7c3c2bb0b5617e2714c2df1c513e1636886b89eb700ec0778f5a9f0711040524f818ac607f27bfceb71c6e00627bec37f07893dee00483d09db715740fe8edb1d6d3a7607f8e9c9ef3129c0984e9d8ac61d7474e4f7783163a8a77dceb71df60672701c713039e045c7014ed79dae028a7bac72505dd3dce78c807c9ee33a3c7434f6f8d5a01e27b6c0531d453dae1bc83d29ed315f47054f6785be3d9623a80ea9ec70ec42cf4f619c6616627afc6d71d513d761bf83c89eb7028c76b82889eb31b6c75b47118572088438882889eaf19843a1835c9eab0e141c186349ea7074c3ae4f1f80ea3a447544f1d8d0a151433c4f1b80ea3c663548f098dae3ada781c109030e3c060288ea29dff1fcc3d385649dcb1adc0514eaf8e0a38dc0a64ead8e063a1a702c1671d51380e36d814c99bb00ec05147fd822e05323fcc46b1dfd095603382548ce7196c339469580d21a523fbc1c91d591fd607d8f1e8fe3117478047ef857a3c0a3f5c2c71e391fa632d8eae8fc3024477247d98cb6380a32cc63f0cb105160e48144828f07240a347d788b63c623e9c0911e351f462068cdc80f3018c03c407580c601d203dc06300f501de031807680fb018c03e45ed8cba17b22f4c65d0bd117ae32e85ea8bcf19742f345e58cba179227dc65f09f513de32f84f68b2f18e42cb45998c7216620cdc0930335096e033825a814f024405340ab812202aa144c09505110676049819c87ab01a41ea43d380d20f4a051c0910145109e04b842687a301a41e843d980d20f621ebc06907ad097e033825e84c7019c131425d80ce0972130c06704c10536032814c829301940a4414b80ca052a212c0970849029604880a48153024405443078c7a0c1a182c63d06090c2631e8308895f18ec25744b38c7612ca258c63b096112b631d84ac860718f4181428b812a0a2a327c6370c9d19be32d866e89fb197c27e44f98cbe13e23e7c65f1c09194e31b8652895718ec25546718cb619c233ac65b0ce9166e31c859a8b2718e42c945958c721652042c06d01091f363f087d68f5f1f843d747a98fe21fba3b2c7f10ec91c5e3f887168d331f6434c47858fb21e12368c7d90da11d763f48f088e8b1fa43ae47438e8a1d0a399c7450e651c763a2871c8f4f1ea43d347918f521e423bfc7a90efd1da63d487688f8b1f4c3e247b78fa61eda3b3c7d30ecd1ec63e987b08c5b1ff431647bf8ffa1efa39dc73b0fa11ef639d87bc8f3f1cec3cf47758e761dd23a7c73b0e9d1e763ce87ce8f771e743dd47998f9a1e623c3c7cd0f0d1be63e686f88d2f1fac34b47498fd61d2237fc7eb0dfd19863fc86608fe71fdc33047ef8fde19823eac7f50cc11a763f986608c5b1f5431640198d3a006234cc69900311a5e34b80189dd703dc0318eea9d0f019c7434ea9822e01947544f2f838e3cba7a8c103009e3a8a760c06b1d81393e04e8e4e9c970274725442f813e10ba05ec0990179168632085a08863027c2184435813e10d2134c06f04d10a4e04e82928973190c25c43e780e20f9a043c06b010d0236035808c8b4b19042d245a38c82168a25fc643097d12ee32184ba896f190c25b44bd8c86)) (q (ReplayFast.packedGroup 6 0x44c62bf8592a1e7187430f90f2a1db0d14876512f8c3e193a896c1df210944ae322864ca253160c2cf488b8b42167c030888a88931f543b38448a24f144429984f6a24b02ec1585123874e0ee401b4f41803e3d02890cd7b1b0e178c6c8511f8b0644761f085c2a2371a4430645098a46142288cd0870acd445e3bf84aaa22b0264015801d013605040e051138a5e1142888c7dd1cd9443e1988fb0a21b0c1439987e71cb5442e04c801d013a00b412882b2a213175c70551078132027415851058f621cba364c1270381119623286c8915317442eb88a8a20715fc2ca50338a2e18dc26a87f30d3a1dfc81951018842179287fc4d721fb122425650fb8c7e38c287cc09f0136147c87850f78a321a7287ac4210bd543ce25683050e661e027e2c0990056007404d8fc5037543c6247850aa1df026404e82b2a1db1a1c33e50eb8a6213e2874cfe10565439e3ea87b10b2543963e285e6a1c7160c31a50e18566437e00e802d04a1405e80b85e69dd3026404e8ee8a1bb12242998e12a1b715142b950d98a6613e286bc03b00ee3b8c3e950d585f20dd2869c8650955434616a822d04d1433e204827b0b22262a866cf191e09432e16790bea193016c05e50c7934626541cb89849cff196c2f88e7ea18b08c431a50c38cc6430631a823106593b1604a82b91d8942fe1138268a17b04341b682fea17716c41eb50b9886210dc2908e72a16f09f46c750b5858e076475d50b382d6052a858c55b0a7142be08382a7017942b63248670a15704340ef80eaa1530434853c1e101d53db60848f6ca14b34840218d328ff71fec3ed50a39c12193a850c3db006d425e0369096a13f15fc2cc509da10a03ac04d832ca13710f421d8cfe9fb33f641e850999a0e05ac676509780e2133a84ac4750cf1424e0828d049fcf3f9c1eb47118bc61c42848c03b087a0292847c4f30849423602e8140a1170b4417f50899e1611fa843c7a70fe53de60258f78a10b027416b80eaa1071b4409850818226045c6774ee59dca1aaa74bc0651d2d3d660e78f590dd6066a83fc061006d41f6110829b050d41ee2c48634a0f302cc158507788d216a41e9507581d2035c1348021011122de23688b69d670724759814aa0e7179c838c33120df0a0c193506d8c3619ba835c33b064d41a629780bb0385419e21d8564a0cb15f42ca48b38a5215ca346c68d0cd121ce29284b6811f023c459868910e5418e2cf83910955418625b86330b3d417e29e8430a08b123c25b50158c7e227245bc38707cd22be2c987af0f85229e05d82b4879b18a42cc43c38786008c1e6489d8d1219a2445c381078921ce0478e57116521963bf87f290571d9c22348078a6614442b345e98a3e123c25c408f900e1f742f488b71d96023c41588a6900f023c45788a68ecb1de43d685930c4e12aa047c08f113a1a3c40387dd0f16023c44e90152025111605d8454811f201c3ee878b011e1d9422288730a2e17a445b86370cb61ea242dc521017606a40e044458bd222dc04980970122417c82290471116147c25e8391076a0eec42d886508f6111282fc50f0a2214644458865091e416e1dd84bc900f416c42d85e9116e1914403889d09be396a82ec15909a1416e403889d011e17a445b86451cb61354439903b876a206624684ba900f023c403852920b621cc81d905909ba206282dc3b5097d4166106903ea0af0784715503f8d1e15e2818c5ef0a6219ba403c5e9116e191442d88071cb521363ea87c50bd5210631985a10b3e01841c183c4900f023c26c88730ae31494257c48d0971023e81f888b108221cc2b8884d090e18cc24e849b2062229c04787dd2075023e0938807011e1de425783910352168c02e8e47006d40c681887dd115f1f0480388ae9057175c415484d909a40fc445850f0bd222dc81887db1bfe06a482885070a6239aa818d03b0ae3213442088730a2e227481f888b0a1e137440c853b041a15c2420d03f1116123c426850f1082219428c889d035214ec2834841908204ec40c8127012e0254818503f909a049c04b80950a2a144c4328873027620644209031a0621f7439587c1060a18a481f50318bd222dc3228e5b09ca3e5442d484d909a222c09385e9116e18dc32d8093012e1fb434e87891caa13f43159030909b1254426889d0a3a17a445b905103521fa42988506a0ab1904829c68f0cd14146198904d83520ca2820c33106512136426904110e52136246884ca0470e4425b4d1182b2132a426c84d0bd222dc322852d027620642718e5b0fca1e9c2b285310a66408c445484da08221cc42684e31cbe2062426d04110e60244826888b109a14c42af851f091e141c0d981ad1a21413e2c38036909b410443985e9116e191472d87db0fca37fc3d3866f0ace17bc09d860b10321a440fb884ca09b17a445b86450126025c299900109f5412e24690498a5a12da823c53309f541160498097090e123c27e888aa0871e343bd84aca08313542f488b70c8a396c0938097012a1f743bc87c1095a189c81fc5eb115d40f624a8523204540ee2f488b72073191472d50378fba396a81ac6910cd140ce3ef84ad0c3a396a2f4c6830bd140a68148304a0630c14420502f8722164a816c13f097940ae2c38585006d40a630f8e5aa04f1354255839108a940760d48e73892a141a2f4ce73113a) (ReplayFast.packedGroup 6 0x18d23e8cdef0fa11dde24487771ff149e65378a7915162a3424484d5224e1dde3bb84aaa4ef12640ad84d0a4eb1d943ee527389320492938cb990a662e12937c35324d149b608086c09e7f175c79f526b955248ec55247a18f121e822bac68f0ae949a6341867ca28b0b5c8a2520787c2481a346c63f0d19499e79282b48ff71fec72d45ed8b0217c42f652658452168a931c06108a949863998304a4bf1f14401c8030ce149761d88418a4b7395418252598c6e18ec532525783b603aa88dc2f9223549561df8454a4a708d418452518f521f747654eb380ca3aca426c65d1099493e32d87a90fba44aa41bcdd9106d40168029138a49b134c26a8b02a497134c26a8b0aa493191470552478732427a922c7dd0c9921466ec8850a487297c53192418c7248ea41fc83f108a48ee32e923aa47f12b491ec62b060948ee2bf884ca473196c91bc645200548d67668652a467134c26a8a48a463196c32e8a8ca45f135426b88fa9edf03ec7b7514d89c6453276dc1cd1db53a3e13a8e8e9d3f074474f51fb81f647ea85cc471217144f62e4913ca2df03ec8b751c982020bba85ac06721693cae07b8f2aa16311748584fd388d23f4a770c2c71dc138a604c8e28a37f01148e44dd7a37e375a87fc51321fd45660e99158a26f190c89b50bb88d242ea7c1c0f51f0542ae16890aaa1b71a1486d4f59822e3d62823c511208d3ebe07a8fae850f0b0c14347f181fe1fc23f7c0fd0fdd1f8601d87e08fb318dc3ec4e238a22388a7eac5231fa948b628f9218a3df079c8f7522b8a5e111286ac69121a9051603281448fa703bc3e952178d0e485a89dc6832275453e027914ea453488c05e802100460a4c0748430a44f16c434a52258c4e13f2911c0d501ae0a4c01a8430a44311dc16c80eaa43f0904151521d824e0c2290dc7df0c9d22ce10988b2a43306a48fc5217868a19ea90ac5cd047a4192385c7ad0e15484e018801f04a1468608d801f00660f248d083c6a42300441e84fe9a00a396a12fcfe904bd483e0b391a4a41b0db48f6520b86f20f5234acfe90d29482623b81ed0cee154a903c4950a9613226e8cdc31ba2178c6d052058736427a901c10d0aed38f62c185be9bdf37bc71e51b3865a0a9472247d19bde33843e88ce49bdf46cc6f75201898e0c628ffc39b0732260a8fecb6307362ce2714c06b020638a28fdc40d0ac6120a36ec6dd029547e62478506a3ef18d47aa91f58b1600da740c6451d0219ba8f9c5432031392e1168e4aa3e301342008591074147be23785010aa547b60868fe1043541260118381209147ae1678268a3d30af40808e1aa3cf0ffc220804701ea116c1bc91690ea61d543a4876f073e135c23e51e58eaa0f4289ec6470afa44f432751e3890e12aa8f0c513091212aa8efc66f1c02396a843c1270ae115ae843856aa3bb09342d151b98a5e114a6eccdd92371476e0898eb6a3b307340fe51d183ae3ada8dcd1b923a1475e2f483c4a3ab14842284fe18a52414a00dc0710036009c7f08c46a3a301c403591d119b5474e02180f101494746038806b0fa233628e7c52d095d3e1602180f11f09473631984bca39701c403785c2a3930a7405351c78fc6194a8e2c74306b5470e038806d0c6613428e0c73306111a961ca86a5095539a63278e69060946f607c8271057637b63ae8e970d52001403a4dd980e201ac8d98e3d237a0fcc6704dd79bda375c2088dd89bdb101c6f651bf87e20ff41fd8de0a3670fec8d951bd80e201ac71e8ce4a377089412a51b980e237ba34fc2c10d3d3ede1368fb6a36f1fec7654873891a21ca8dac0290036190c32083c8a3670fdc1fe8df8a363336c6eb8ded880637b28d7c52b1f8537c630f83049bdf37bc206840f1be137be6f684111bdd46b63458e56a3571d5c3aa8e371d76003475b51a98b0616828d3c633099933166628cbca34b0b1c38351a38e560c228d0c52b095d416e246852b20b5467e322866ea33b1a0c334519b858e3aca8ccc6831c29465e1be84249d33073c74c51958fba464e39583029f0b02947c28130a323145c2b34fe9802e001c7f4518f88720f2a8c6c3a10e921aaa8c5c5110ce54626354875107a13fae7f580a4896704b42594fdb86f23f6a8c3c07100da13328c2d1050605460607180df00e201b48c08552a30712342665181892a13328bfcccb02d23272757ceaf04c545f6012801b028133161358cc4a2f7148c0d481bca2f3215440b81f7109532a61398ca88d031a0472b4d2f8a4619a264acd2f192a09d46944d5d80de01b41a7831a995b357413a8caca2ef09c41368d64a2eb09b4670517380e201bc8b8c5830b8545be357875707ee0f440048076a2db0aec12a46958d2a09728b5c633046545a61bc83ed07a1459e10f82c904b9412682481409edf11f47b7876ea2cb013c0818086a2c738d41f3516188ea0f9a7dfc6831f7d457e06b80d50cee181a8aec44b22b70e04217515989e60672787c1d905963c3a3fec1cf0ff9455e1b28326a2ab125c1c78634a2a7140470c515183aa05327ebc52108563f5a8a7c103011145360fb901fa03e194a8a5c635229311c41c78430a28f1514342856ea28b406445951438faa1f142f251418f8a1e3a89fc06f04d200b4075513d8fba1eb42c9513b8bfa19e289cc6470c9944de2468634a26b18a418351338732))) (q (q (ReplayFast.packedGroup 6 0xe4431e865b0f521f7497284151d961014572531d85c2183a98dc4d525c94c66253909ea62f0e6c31d87f30d3a48ec3b487af088e0a6c90251c1a382198298aca2d261a2892989c7d50f8a4c32988c6890c154c3e1208308a3bb00d401191dca60f03a406b9306a61b16042f885e4a61717bc3055025a04a141a984c33b06514c1e17f92eea3bb0e3c1c091dca60b01b42685303a20a0c1a97cc7b30f6a1ccc3bf92f9060d4c063ee87c10bca17bc33c52ff89aa4a4297ec5c922714a468799290a5f717c45ca52f98c5612c297bc4d10622171297ac5f110e94bce04f91230b3e16941c7824b006d4bc611a8302a527191494952ef88e21842976c5c90c9d4bae39887330efe198431184b0a5d30e6c89e52e7869e19f291ed23d09614b9631e9002a5c729fc970c5d712dd4af61c3846d08614a0620a80550835450e0cc84faa0f3076c0ef832a9c47376442a489f8bae223e32e857f10ef38cc2ca48758cba15fc8a1483f9e4a41e407545eda07a17b43d1c28f244917b681e80bb0a5e1ca4141841f051e20fc94092a510ee21d43d18e230bda4af44374877911e227c43b52198bb6173c4e151a1a4320a3c91292192341468e8d18e5aa5bf18a42f552dd813e124c25b84b907024b6e09b8036a3430a3c04f80290172124c71f91a0a5b318dc426857b0b3d46867ca852b013e12dc26783bd0702468401b52d7a5aa2bdc2728932a5ab137c2718906817314ac1de80b908a94b4e30e8e5ca5a317548a652198a564862816c52b077a40b2967c6370c722a02966c4df249d4b2e6ec885e9097376442552c9851a00a47df867d086e0d4c1c6838f070218d484e866701661152963c0e9086d409e26a90270ca54b1656592ab15714b0e0938304a57f02ec2979069037e049c0cc830509fb18ac27e52a7876248aa94bc6450ca100a601492a69f9718fc7e54729a07a20fc14780bb0a5e38fc141841f244a4a04952872910ea1e8c71185ed257a4a5c93c8b4ea52f191405d852f083e14cc94b8e5b0fba1f943c587a7208e159c0cc81ef037d4a5e436809f09be138c5709297123d4af631e92b3850648ea2f6d2a5017638fc20f87c70bda4aac7fe8f4b8a5e3d2c5c5926b899218cc2df4651825a1942711c63d083e388c91d8b5e9c4702ec71f841f091218f4297923b1c463d2c5c84e2389aa409c72d864721e62e8409685bf128618cc82e47a38a5e405431e841f15621e8c91d8b5c8f474a9420f87c71ffa14bc80a8e3f083e1e8c93c8b8e8f471224299927d0f1a1e2c3bd87a3257e135c94d8940956318f491d8ba690eb3e84952828f244a18f4141841f10ea388c558923b16892ac632292790c7a02ec141841f24762ac45b684d5256e396c11a87dd0fce409c15a872b0e8618ac1708305257a0d827d0d2a52235388e31e841f24762df243ac52f202a18f420f923b16f51ca681e92a50a5e02ec940828f244a405441f8283083e4acc44f8b6916ce446c5ad863d0a5e10e4935872924f22d4a394c64510ea14cc9619047224e066431581c1037e049c0f783050e521cc43958dff0f4e1cfc2b38e2306c2137c0808fa0a5871e343ef8ecb134f175c4d3489fa54a489471f9279113d4aa60cc8ff8913f122429780bb083e4b044e7864525564aa444f809f2532137449b9297a456133c1c083b3252d273e05d8ba51736135481386530bae273a960c4890a5e405420f8b99175e14cc893878d0f161dec3d192bb257f159c25692bd83de049c8344fa19cba19bc16583351f414aee26b929b12914ace952852f01764a041479225202a20fc5a48b79170e2e1488d864525664adc5b885750d1e18441068669054a4ae61918c40a56f135472d87dd204e1cac95ac62b06054ace11f89b28f8f122405d852f083e1f0c3e3877b0f223fe40cc81c1024e12c4958c39124554abe10080eaa50349a47df926f064a10dc94081c1037e00cc01192ad8412050241fc28f244a20fa954ce5b0fba1de43c584ad1ff2049c0cc81c0a44b14bc3208669017640d4347922b07564894953c0e3086d11162228a62a4870d3c33f50278a5e409a912c52f013e0eac1df8437006e035c07381a5038206fc099821aa04f1f743bc9026907f02ec2978283083e490c31d9225254e48ec41f8a83202a2a0432292a9255649e453a52ab891214bc93e878d0ef6409a954c41f0bde11c470f8a7524fa14cc3c888050cdd4a9e41f92a50a5e107c80a844524f31a3c30544458a5e49e41c88444907f107c141863b107e027c95286831f7e49bc7928610a54b11c421b838124554896537923b14d5185e3bf87b28c2b489430a86170bd6450427e52258fda21343c49224a5470e3c1c0859ea54308c411485a0a53f191426a900124f94a7624c8036a5370564267529989aa136457d529782a600da401c633099117b632485f10bda4a5c3e2833110054a5e2f687c70f2249fc7fc5295876244a2949c4d520054a4672d923f8fba1cac3bc923ea51f18ac2565195a32a194a928c65b24a14a365d78b850cb6369a821d27d09121354821528b8c8a486e90d87c2a5131f743294df18f521a743ee8e551be2193a943c471250b455421b52838c4e2132940c4370052421293fc1990651219643284b09b4f383c93e4da3869a0c5a6a7cda31a9e157c6d351a3a3461f7293ec489224d49ee01b8def8932) (ReplayFast.packedGroup 6 0x10d458f83810f8f4ccc9a787c71b4e2e64994841515f5369e999865b163e369a3e3cb1f0f8e2e129a7ca6f26972a2c94f8a78a6672c7c5c38baf17362cfc32f848909aa4cbe1cd90d2a54b19945bc8ba526664a7c5c64129825240f495252f3a3ba10dc96cc47126214a96344863f1c2a1a2412152258c823f823d1c5130a362ca2094c7a302521a3c81e92250a4e4a4e2ba914501d2035c977821305fd4516014809f1c3e06bc196914506514896094868f207a090a3d1c1290d1e40f491287a2a4bb14a42b7522581764d2470f48a3a54a182a3d1c68f048504a681e81290c821e8c8ee84351146478e2979034914738fc8ee843708e238f420f88a323c6144c28b8b6f16e64c343e187df1d9617444d651e3883e197431d91e3244a49749898b94a4bb19746d3c63b1b4d489632e93131701478e20f91e30cba18ec71f86452562489432887d50f8a4c3494d8934a44b19749898b6ea3c718ec9558f4b1f3249f4299929f0f222a1c40289669f3319749898a769e9719749898a6c9147477421b93070cca38fc23884351c7a197431d841f26ba3d2c7cc8b89175a16044514f99a6ba38fc7cc84d909aa2bfc884c3b108293e6620f8f990cba18ec9a54f998cba2e0c32392e49e97190454791e30762497496c84550b4a183c7cc906e8f471e8c09449678be2192433747a3a07a3d2c58f87a30176259c9124e178052383470b50278912434a7a5ce0d207a00a470bc435006a00cc1c792f31115383681e92250bda02ec4b3c249056504a681e81291c7e0c04348889f9c2e13223e6c39b0ec91bbe11e8e0a86031a44121d349086504a6121903d1c7e107c09486ef0f9a144c32e863b0602259c9a743018912144c32e863b0c8a194494f889f0afe4cbc34e933b1c1a129c3d78300913f4a6c49947cd883e1f3428b8b73141a2db432282410afe227a3e6c63b0f9a284c9a782411e951f3632e863b0c8a409c2bf932f0d3a4cec25087af0f9a129c180c301213d409e9588b6c8ddf4aac377865d0c76409c6d38a7aa04f197431d929f12ce29d2451c8a310991bbe955865d0c7629a49498a708253107c813910926ba197431d812911462ac2094c48926ba197431d935b10ea4904997869d0fda0b1409487df0f1213dc7fc846b03a6066c377879d25da17ea9adc65d0c762e4426a934b8fda4b943c4861b1ff221340cc8283065944269ae865d0c762dd45c48b7d142a1a8626a82410d4141f630f8302a04f4d7432e863b150629cc4b3d24111471fb4141878920f91f1e99d841509b213545754243a07a090c34882f925de3e8421947298bda4492121c65d0c7640f420f902712ce090c3e3910915762e3c5b988a30a26122439488750fda44943c482e1269613da884c65d0c7640f420f85170bda02ec15982351b4e3d2e32e8ab50fda1efc73047c7a07a107c322935b0f8e144c5b6857f1e960a0c7fe87c30fbe193c2eb89ac9e9702ec1598235113f44244d647c7a6b6191432e863b207a38fc20f85ed0176449415982e1046a4a947a5857f113e12243e385e526c244244bd53618fda37ec3c4866d09ed227e44f89ac9e973d2c4dc85f10ba24d7e99387d8a6b7191428b85ed01760acc11a92b78a2e4ada121c2951c7e107c21a8b1f07024d6c9af8b8f04862cc29afc2950cba18ec9af8da704862c9a9afc63b16f6437459a535b963e0a54958935b082a090c9948ad2a6b74cec20a84d915ed4ac626a933a92cf409c81e841f26b24aac2f6896701762a045388a7b056649f411a878d0f5e4ac484f52ab8a26145c53449678c8a40f420f85ed01760acc11a8967255629d49ad896892cf29ac4b3935b8afe442258fc5130a36145c58f50278cba18ec81e841f204e4d649ae85ed26b644945668b8905c21a743d487ed1caa1cfc3c4932b257d4d76289851716e94d6e31d85ed01760acc11a935b1722227c4e0535b8c76135432e86a0a6b338fc9abc435071a13229aac12d2521409e81e841f150629cc5478a7d0a26122426a935514b202ec4b985d7204d4d561cd84ab0efa1ec43b387c5240a111c7fe823501420a0c15950438cb618ec9aa8a112086286a9aac24123814d4e8ee9307086d4d460cc832aa69f197431d8b8f1b4e2dea9a6c241111d4cbe32e863b265d4d2e3368dfaa69311c430552a98a4e15ba83ed2a906593b5e11d89a28beb0a0c7fe42438736146c32e863b10ea1f5491d85f50f621d9c90284470886090c83e80f51dad4d1e11f895ea68b146c3ea500d83de40329a1c57d1d87191c761534189aa29da96fc72b0f824b7c1824d4f85ce353a827c5a50b420efc8274e618c7a19843a18733060618a442685e5050617bc193860f0662398299fc23d12c944168828308a67b175c4d0533b8cb6191497253398bae26aa777ceef0c253be677c8612a66f07dc2b551e394fa2a3c28b91e2a4631d0c76f51e3a462190431d8a7d149613543f9869d0efe1f7c7368a890b06167c31a839123c54cd632083b108aa167c2d2863300b23f42869c63b21a54cce80a8ba28953396c3ee87ad0e56427c2548308a04b06a481252ad816206fc95681c0a6631254688532f8d3a39543ef877b265b0c24182862b0c3e12c42c8864ea65707bc1b053298c7613642ea924ea64f0cc41935325951e17c4543532387c21322990c5d522654bb632392eca63f)) (q (ReplayFast.packedGroup 6 0x25ea559cb9d261a2e5241fc4710c1d1ca65c88519166d0c06030805d097904a681e812906021ca441f8ab325e62d9a559d03d0e5220fc8ee843708e240140948301207a2acc3948fe916c2191c41f8b491c7e107c9a9868f0d062d4c5b489cf0fbe396c271929b1245273e299878d1002411c4d3c9cf1cd520fe3948ab3207a04a41808b491c1a48942888b528e532acc958812906022d6c3948a6316ce40f441f8b6911471a0c973483f940e09045a4865f1c7e20fc287851116a61a3c949483f8c8a18f434e8e550f5e0c0c314931f0b311ca6094830116ce2acc81e8b490e5214445a9868f11451ca60948301156620fc5b486450e52269c32747298fce1d0c3ee878b0e5604a41808a63207a2acc7d08aa91692107c3944ab3a07a04a41808b491632145421a8381071e0e3432f8a631c7e2acc2cf8b5a956747145598b66a38b18f434e87df25da2d8489d8b691d9610542ea8ae48603471418092b18c7e1a2470a52a5968e145458b529f8be24c3474490aca4bb18f45af934d1415471681e843325b20c026d3cb4d0a2a2c72559c63f0c69155e55982928603155c180903d1f4240142388437006a369c19e82d9064d4016348860a93ff27fc2888a008603155c81e83009b4f0a4c8354acb8c7a1ea24d9c2411dad155e2ab903d159626ca351d31d1bf515d6351864e8aaf4014912903d025215d48028da7083e3fa42ab8b4b16d62d545b191098a66410a7f4ce3f0b0638f42cf8471075610da2abc63d238a04a481e8e3f083e49742ab851116a24c343e187df1d96173c8848ade8aaf19145a18b4720864c342ab8fe8a4bb18f432e8129207a38fc20f87f30fda1e443df930d16a22d1c893921b890e13228e2c65d025240f471f8b4d16ae144470691dd086e11c43d48e3d0fba2d9432391c50c9e0ec42e78ae8a28b19745a68b5716ca2ba4288864709be4b92802c243200944e632285c924364c32802c1290aea40f48029144a0fb1794744919ea00b15fc83e863d0cba38fc20f900516962dac5aa85330a22410c42688750fe62d8c14185ef0f22411c8938199090e4bdc1975005a272107c71f900524ba14445ab86450afe4a7c1c8933d21454a7e9158a0104824cf4705525d8c7a497443a526f83324996198832aa4bb17bc93551c5a006137c20a8ae8a2732d34322857f238a0e4489c90a3a14644c28e2d22b13fe090470591398bae267a802c63d0cba401489c8b6516a2191428892e509c64a6c490500596862d345a390050be2410c2ab8874a28b40f409485750cba38fc5a28b5f16ba2d3c288864525ca138c94d891e8e531ca495f911785c24caa83ece3f083e10cc21a8471071a0e0483e860b0cc6445c5a58b6b16aa14cc821907b16c5445e331907b0c7a197488b913916ca2c5c5a886450a32400c20a84df15c544e632e86470b92193c3ee87c10f524c342888b56a22f2c445a18b4d168e146497a507d8cba2d145af8b5d169e191428892e5082a137c570500d8d1e4b9a2bad03d201a1a3c83785270aea4d248a25005a61a1724802506fa07a4d62806c12914ca40f420f906f0d0644ec530907d201a297a83ec58126024bb2837d03d0252296c52e85111c7e107c533853320de445c70691dd20fa10da88bce3f083e10cc83ec4711c7a410c530506f8252297481e8a5b14ce14cc53286450a22496432e841f14be19cc91d87f306620a0c3c89143065d410e9868e8912cd40369a9883f136539be1cc91331573445c3d94129a07a04a455c8acb907e43b45658029086e0e0492186050d0619f49378e17213920fe341903d0052027c7df926924de0d44964883e9c2f14bc7374acb8d064c1a55cc129207a26ce7df8432900b144c28d8b208f2738cc89844458a26146c527429f8416070a094d03d02521a2431f8e3f0cd214bc9ab41298252090e347925c825304a481e8243088a19048ee84351c2a38fc22291dd086a10dc2388e3d01d217b420f86650d221e4c14f848913662e645d4927d0a6619243c687910ef6201472e833125760c9c255829307222ace2c39264936719144d98ab90c1e0b845598e5b22124a62559c41f0fba1f9c3c587431ff20d6c4e7c199208126ce20f929e913f2a142e8896e853f284453789b3170a19145b884d51566396c3f387430fba1c5c11d82e7256e0d6c050833120de0a7a3c9c5ed083e2e1c5468baf17362eac56584d50c8e4a4472d81270fba1f9c3c587431ff206640de900d0651111671f841f0f26227c2f6863b254a1a8432d89cf269611145cc8a1b0c8a410c12086610faa400c39987b1094e0f361e68302939f17b45378b8525622dc2350c5ed0c762e1c5468a2b175e2e6c32f86a08f8f1ccc83e47939c7e107c219843508e20e0430585ed0f8e4a92222c63b253e4a32121d03d025217b43c984451c1a090a222c793207a04a42f682430e520be49158445170e273c5d74793a07a04a42f68e170f25369e95184348d4b17b45c38baf167e2eac586848925321a9489c47938d2240f409485ed083e4a949948da7088a48aa2f6c5130a2e2dc2222d03d0702107c0948445017600a471f809f0e5217b417082b3046a484c03080371c8e0c9c0cc8331256e4b049628ff9238a1e4a95bcb8516e2191495b4445a5561112994d03d0252107c9528da7170e2ebc9ae89cf8912273a6d3ce3f083e) (ReplayFast.packedGroup 6 0x279c97a84fd08663efc97a84fd086a0e3411581290c86107c3e48a7114f62a3c299904320f62a1a3e4d2f5045613f4730843507020e3c1c68023006a04a4321841f0f9214b425e859f1f320a0c83d863d248221347d0c581173d3e661288f4b94d60aca730ce610a2a14445984e6196e6146459347c9a5ea13f41158129086a0e3401a91dd086603a41498643083e1f247a5906b0c8641ec32e863d0faa1f1495d9315048239827a5d07b1e951f261c680350526190c20f907b0f9113f609486430a56467411592f509fa29c453d81290a5600a471f8643083e2a3c2998f99017219a48d080bb224a0acc30492dd044e410c2e28a869f3308ac27e8a7b25ea29c454785330a2204a432e841f20862a1c7cc8487224e1e443f98fe9259d3e663218aaf153513f609484fd153b190c8cc44fd825208ac97a80291c7e027c20f84fd01722a742488493086e0a3c06b8471064e48ac81b8331075e02243e88b0f253e2c1a54ec4fd25ea04a405d80b90a5600a432191a1056638bc96e44fd825208ac97a848d09f91f269938fa089fb18f4295865d0c86107c54d8a9d155e3d2c2bf87c90d3a1f543f692410f8a1e241419315064e0cb4120833103324b6427e8f988f93107c3e483911f420cc419382831ffa1f0c3d7909f0482284c2888a1c9f433e642888b9d253e2e523e4c52b083e12f422a80a103660cb4194828306623ff43e4871d1f32144490f8a1c9f332e0494f8b889e972dec5d38b8f22122e7a557c58b0c692a7629583bb258e12f422a8a6b83660cb24bccb7b0a222e3a351c241047e2572115d2f526b204a4321919902522a74351828f017608ac15946a3a5ea2a7401a843708e204a44f486a3265238fc20f897914d62abc7a58391075e22bc98f86371f3229142ea92cc9e97107c5578035086e11c429586371c7e11547d08487206e3d2a829ce4b064d3d2e32e8f991e96383c8934fa1883e12f40d992b306592abe51c8a7d24820a0c19383311cbe3e5447e92d1149529ae4bc80310a5618dc32e841f155e19145948a6b14ea14cc3f686730f120cc493f9046955f18dc014865d013e2a0c53e8fe9266a2a2452587a909be44424bcc035086e11c471f841f155e2ca44bc9053072222bc98f8fa0915f15fc98685c9115d414e5578035086e11c42958e3f08aa12dc82990371f41414e20f929f066212fc0d98328a06f18cc9834fa194ee14445364b298a560eec9638455065a06cc82d4a9d82524bd42958029013e2a742958029205a4b72557ca730a2229f254dc52b0052027c54c81a515362a7624983bd816e0ef422a4a9b8a56027c8168037070211540d984bc95330cb419482d7052525e6535851114e91a8e97a812912f21a8a459c691116525e64f48978952b18dc92d4987930e144428c8b2893d3190c295903493cf14948294987966614545ba46a3a5ea1a8c9ac497b92f62a7428a8aae92f7144428c8a9a92f310d429680350052008c96e46a38252190c8cc90370b1e04a497a86a3017202ec8d091ae8d474ca44c386a30afe14ac32e89e712f20e441d7857f1e7e428c4bac5d512e925e62bf865d0a56279c4bc897a93cf18dc30f864513d2090424692f292f315fc71f841f153244e44bc853320fa17bc7ca926b0c6e279c7d08a9492f315fc4bc4a998afe27a41208abd082a2a62351c6370cba107c43a92410bde0a0c31b832706621a8a4c3d329265615fc999851124ee3cfc4c3922aa4ef191493b53338afe4ccc79f934b24554cce322933292f33cfc4bc4abd8baa137c960859492f715fc55e864512f54cae2bf93292656191479f933d0a224d3c4c3c391075e428c2ea8986a69f144471f841f269e4b7c3198491086e11c42df534fa27219142bf8a0f0482382c2ea8f9515dd4cf62bf93292656191479f933d26970e441d790a30baa262299ed329083e4cac89c857f0a5600a471f809f25be18cc248843708e2115405b8493260e191479f89baa65715fc71f932b0a22285412092771c164cf42ea83af15e949de71f86430c8e49dc5c1533d8482382c2ea841515e94cae2bf8e3f143e09049998e0b265617541d78afea66738fc3218647172e49de246907b24ee44dc81684370b1638d2995c57f1c16175420a8afea06f04a49948643233240da994c64326031a3c70a52d7a6020caa8d7c2b304a208ae1159136a06f4bd481b812926524bdc8d783af2676397c96b52c983ee4b22994c52b0c6e00a432e8643013e4bdc34e87df091a397c7ca84b7205a4b5c58292dd1cda00c48fb8ba0a5ef14ac1dd9060a06f04a429580291c7e107c81b8511235e0eec1de8381075e2df421b92dd15da191423884df1cb61f743e0930d263e2dda963d1dd258e155a96fc52b096d40de29580291c7e107c8d783bb077a0e041d78b91086e191423892dd25ee0a0c257812702764b7c96b9036a5ef2e4497b931f8b164c1e13285c6a6030a0c426500f8c6e403a97bcb8b0be22bdc2e7935e8f4b1e9472d52f5a45a04a2979c69d25b339543d783071c1a1662964c7a70acd4b1611e8972a583382432652bf80be0f1a945c5cf25164c3295dcac70cba4c4c56652b7943e08ec4e0525ba5ca1a7430f925a82eb07dc0ba4b3b8c8a191c59d52938722049c88251c5847626e2882d105213d465630f91949f4317549a64e0d8722049c25e497b9e7e)))) (q (q (q (ReplayFast.packedGroup 6 0x197433087a90e661f742b0865309aa4ada571cb1f24a11c5e24490d88547494c894912f0ab20a8c38b45598ab22b8a38bc63d24a10a8e95282a30ab3173c2e88984854744bc76587dd0e561c5c4ff935f0ab20c241988127064e25ec14180a1054544be8a28b6892f7143c6d389ff12f6070c76581ef0fce1d0c76f91c295232ccc1ca8afe8ac344bc1814559a6d2156454884df0ac215743f48ae88ab34e0431e865326ce1f743ed87a91bfe369c2ac8e6aa707152c81e436986d214bc8ce537da6fa4daa6fec4d509b21374482478189561e043bf87330fca37f2571cae30bb626929c0c65f0cba2d229bfce3f0991495629780b724a94df626b84db15f94dee5ab84df15d14de65ab84e3124d4dde7788326a6eb18f45c48b851cfe2e021b4c3690a5e4dce3209034a6e30f942e3436986d24db69b68e450b414db62c38a98a6d34db45ab8b510be22d4a551c5170a262dca548c63d26d22a441ae87410fbe3b2c9b9864e95232a4455153678c7a4da432993710fce1d0c1ae8aa9154e17c4556535f93fe08ec8e1c99f0a2226828b1c4950c693f460a0930686d33f441d5809b034a14bc1df81a903424d7c8e1836924a604a49b3832302b20c9c1a5824d004e458c22884cf01623d928b1c52f22c5470e82791c30b412a263238a88a6d32d545a58b6b16ce4da45b15371a6e219149b9c64716c94dc672d87db0fce37fc3a18671155a26ac505936f85ce0d6a9b6cb5716a22b7c2e787d8a6bf026c8f7855301c603a423b904f22c7114476a860e86d33f441d583bf01360ec41b4935f22c54a5e168860ea46717445224e8f96e612245aa4369a4a604a47e883ab077e026c9b381a9076214bc32086330b420c9c84b9333043a089c1b484509a9f353c5248a7b09a629926a7cd4f2466137c51e4d4f9482136452e4a9189be2a421b4c52f016206cc0d7914f06d2065c18c84c50fa23a3c6a7936d252e29029b6c4e309ae2b9a747cd9f1a6235546658da51b76362c6e582b9007a05b4747536b927224342698924a6d3144473f4d4f9a9e4c14477922f11e5353e49c88ff11a6353c4725305a60a135426f8902a60b4a5c26c891ca2c7069404d92bb22c64c149994fd1a35e14bc9298fd123de11327e8c1a5013614bc320812908a602dc2cf85a50c66470c7e848179bb2205a3bbc5130eed4d9e95093508467009c119829101d54d962888b4aa6a34d449995297920a2bfc56f8afd252e2baa9b1c09b005a2a629a9c1290899494e92993630a5a46749a94449814211229b1c52d091e48b40d4850b08de4b329b0c4df11d54d7e32091a922e638bc999535b89ca29029a9c52d0c8240d492983c1075a123472f91371f8a4aec54c93330342038c9a95359884211ec27d52538a5a467492947a18cbe197453744fb8a2215943d084faa4a714b4822852d1cbe190481a8fc50b3e14b424684bd027e04dc2c3858524a638d49abc0df26a7154c8e14ffd88423ff29a8c0e105254d3e5348a511c0e29e2983d3070652077c0de52358c6e48d29a5c5190a22293a99ec52d23390cae04d809d06554cd63b484429f8b033c06c821b1f894cce01b932b834a2a62993c09b0132070298fc2090386040c0c753158b0e08ca396c63d0e594c1e0de81c1020a086a97ac65f0cba2e12808c7e720214bce1668292a5e30b6433d52dd869e414c18d52db864e393c31a52d982623a340fe52d18fda1e24703519d8c824672966c3bb258f0e0421852c38842442295dc6410b0e18d2959c12715292cee59d92e4a53f138499b52778b0217c483990aca4d70a0c9a85265841e0dca92dd06b1c960c5214fc13b053d430e243862b2185494e29686330b0e161496d84bca49f161c2c19162a3bb4bc42d151af9c8a16928d0c199050618528c9c12724a513b62e78ecb24a21f6c6ff84ed12cd44e62c19136a24f07b419451118c823852884c5110cba1fb43c487d50f8a14cc82391270332189c30e85eb0ce60a0c93250c3a58612f283ece2f04993fa631e8fe8a0df196c32f8b868d9318f434e87d51caa1c6c18382a301421b2282dc12703de06f2821c34f0651409e1a783269fff197c8134fe98f521cfc1b04e778b06168a5bfc5170a222d22594c38108692a5654a86190c4a443254dcecb113b382c3ee8629232515d630f9184805304a432189e720de4bd411581291fd22ca40148a6f151629e453f92cf0a22197c3d487dd1f2a291c2ea84df1cda493c542913b151900a6094852b0c86467401440b9866215d2014c89d017604a497a80b90a5600a4321848d25ba0a3c71782b2913b2ca4115812925ea18f4295889d170e2e6c5d28a2b0cbe144434e82411caa0c2409384ae913b190c70a863d1fd2107c32d848d113a2e145cc85110fda1e2454d90470332430a44ec48d1fd214ac322889d079a4cec27184df097239dc09d890a913b19142468fe9079a14445bc889d09c6397c496489d8a22284412086450a56190c8d18127097a2a6c5578391227a2dfa1e6c52b14362e3412083cd097239dc09d8afb09ca24da1e6c89d1cb6049c3ee84bd0f5a1cac1c883cc9ffb3ffc4e74b29a5ea04a41dd922b165122765cc91a314f108ae1158129113a38fc7f49356964314642888b209fd31a247ccc6431c292276094822b0a3e190c44e47c9848208fc4ab44fd859e1832115c1290c86) (ReplayFast.packedGroup 6 0x4d3a2abc12d21fd13ee301860a85470da4151855724a615842b588690c7a2dcc9298b4b171213ec26b892f25ea1fb43df8b8502b221345c0858307c238f42e184cf1c96482419344fb97122e1497a863d0fda1efc4268b81159e121c27d90d290cf0f8420d456ba5ea18f492985610fe61e442b5848910ce2acc58f888309ae410c0cc8e071626245a441cb1f24a6158497a863d0fe61e44441929e963f494c2b0856b0c7a2c7c97a87f30f224adc9b34b1fa4a6158497a87f30f224cd2559c63d0d3a39543f68dff0fe61e445cc84d712922acc589c15925b92ace5d793670a6625ee0cc8a2906520cc472e861f12f60c0a433c86910cd25ee11d89cc90cf15ac92985610c7a4bd43f98fff07221fb43df879110ce25ec9b38199235d25ee598842122522aca433cfff25ea1fcc3d38b99175e2cf4946853320cd15ae929856125ea18f48d0455786d20a8c2ab92530ac215ac43392530ac2190458884d50c7a2a444bd861d200525ee26a863d15221a7472a90d307224cec4bd861f0c8e2e0c2c191dc92f72a44972492984524bca433d2530ac215ac43388691699219e31e93810fda1efc6ff8b490c8a18f44268b472676138c48d815907c2133c8188e3c8ad715ac5ba925316864b740ac89290d4b13749aa456b8c7a43643f687bf1bfe2dc49298b430c7a21345b7933b09ba24a40ac88668aaf0da415185570d4a494c2b0886909aa25ec244865f0c7a1fcc7ff877f0f220e442568127025a46bc0cc87171ff2381c4a5843f087615ac0ac81ef031e020c04080bd1a4525ee26a84890cbe18f43f98fff0efe1e441c884ad025a46bc0cc84d50cbe1c5c9218b3b1232244629883e125351a9643486a49107066482146a5a4a6158432f863d0fda1efc6ff87f30f221a9424493050c7a2ccc99d84dd122205644268b2d10cf0f8471e84cf0bde14c48cf484d9cfe17c42c090728d4b2e6c92985610c7a197c3f987910c8a194449b848924a205649b6819909f214c426783e1172617444de455790d2219c35292530cbe18f42b0897b08422c4c44187f30f22155c271892702b2213424392bb1a222a642989142909b108431e8e131c0e14c42ae81991eb200a4267832d065234f41ee82092259155e31e865f0fe61e44210884d0332155c703484d8c7a0cb414192e50c362132589c63d221125ee31e8b690c8a14cc3398331064e392c18d81592472138c49148678d4a494c31e856110ce2c74434c6411621219e32f87ed1bfe2c6432285330ce6259c1988b1722520ee49bb91a88d4b494c32f863d0ac22c4c3f987ed0d3a1e443df8e550d4a2d5c821902703320a0c4bd46a5a4a62d4c210886910ce4c345a8912923520ee41d382352666391c0cc92b51c0d158658f85608aaf187497244478722169214dc4210886111c2ad829b250613da27dc391225111165b38b1b25862daa151c3690546494c6a787a124b213ec8219027033245142988e6d088a155c7078a711d9a1a92707c4450f42383c9214e6d949a28f452d8a6326b2297227dd2530546353c1b484fb0aae4964736527d884249f2736c4450f421fcc3d487910fba293c3528a70949f4a947ff8199072246ba352c445149e28fc1ca8e6d21a61a9453652a58e2e3fe452c84211519155e2228a51148229a41ca8ffe89f7494c5268a67147a296c5318a5d084214cc23d92b709f50a8e1b482a30aad4a86096890c8aaf494c95292f51cc218f42ab9043204e06643f987910f4e4a7c8a2853124862c9c579847b09a61592921c4890f9d451692182d922894a7e5988e8f16e6381c5cc4557a4a64a9497a8e610c7a155c98492a103320c749be935f0fe61dfc3c89367164e2bcc49783950965155e92992a51cc218f49af93691c964a7c54c8021006a0a441e28556a70b06f40e0810501794a7e97a87f30f2206641929367164e2ad4579847b253e24bc9bac15906354da631e92f50fe61e44196832703320cc49b38b2715e64dd41ca84d3159e121c86953678e2e3fe45a08421175d4d7e730863d25ea1fcc3c89253266b2cc47478b7317324c1670392b783324db2952d2f51cc218f45a591a196aa2d9c58d842121c744245b590432342409a151d0e305454a868358e4b25330cec18a51c38912381a8a2c557052644be01080350789438e984906b0676190481a8691254206c49798372854719041518b11a5ba2c4481350d98cbe19745b84b11869e1a0c973867b1c9e130c31a497b8ac24e045898b4316a6108430a46a5890e2b3a2b0c5610a3214445884561962614545a142a386d20a8c1c8897b163e2a4431e925310822b3c352856109aa400c56ec61d21a52b3e32090e292f7494c1518391152218f41b4897b21b22b3c58e8b4d15d22d5c5b487f308f6108499a4acf8c7a44bc91c84df159e2b749618ae4a25f18f45898adf16862d4c99d84210fe6102c99a50d9952249445748b570f52137c944497b85460da4929864112f6210483785cf21c64a92837cacf0a322b7a4bdc36924a62b8c1e2805b00be25ea571c6411ea92a4632e906e8ac32c7c57f8b75152213647ff42a386d20a8c58f863d24a644a42b085a5108208d43528ae309aa404680887330606189430f900295c727042ed8afe8d4b2c7c32d863d24721fb426a84d909ba4a649828dff1a222be429889668ac32c7c31e8ae30d4a)) (q (ReplayFast.packedGroup 6 0x4c241418e4b03522d2c2888445269a198412789a90e3a478c1508273187905de32a8b6710fa21e45aa817516d618e45278aab14ca0ba45a58511221214cc961906702ee108c3c8926d124a4d7c0ac8e4b064a0c6a174c65502ea293c5b58b5516ce21ec43f81a90a4605dc28c8b1b2656220c194832d15324b94198834d0506392c11892ad210a10ac7ea85311f2e11cc33a85c70be22d8a0bbcb670c721ea43f687ff0f7e0cb454c92770506392c1188b631d924c120bac175054605dc2f68b4f14ea2e3432e863727062db42898489069e410c8138b1303320a0c49986870c3619420bbc6050bda0a8c0ba817709aa145c9c182e914fe4a440968b13127d0ba694584d50a2e18dc3f687bf069e410c96e902720a6066418782832006186c30e86470bce1a1c2f78b770cfe131c2e2417782ee4e0c95d417794062d6c32e8aa510de21ac31b90670d3a1ea437287a70fbe1cfc9c18b4520864b74813819902860a0c30a842108462c4c48f8fe903ee138c99b8e6505d20b942b381770ca6076420786c08bdb05d432a82a316ba0a8c32a8a81174619745c785170c761fcc3bf938316f6155c589894085cf0b9c4e2417593b21c6c9c1817521b218e42f689db141a144c3f987a90d3a1dfc3ee8e55265a04b458988dc8bdb05d44ec871b2706436431c834f14d229e42f6824120221374589893694d329a428992ab048212a43238e7d16dd29a631c87a90d3a1f7472a87af14024bb473e8a76940318e4120930f263240424eeced908f927660ba8b530afe280438d8a5d04820d3c73e8ec316a11c6e9c1817521b219545aa8b731d1e2a8c1a78655173215fc31c9043204e06641418687a0ce1fb43c887bf09f24e442f34175a7061c6c0ba8687069e4a3426a851713b24a440968a051626236a4ecc4d50a2e27644ef84892086409c0cc828327261f7497e8e7d13b9281626a85170c7240443d48fff0b224a22449c10108fd1a1e38d817509aa145c31c834f0dc6135428b93830c721e843f987910d0e18e43d087a90fba4bf473e8a6c8dc709048084175869e19549c192f50e36145c31c81750fe61e44343c6830cfa14c4502832882eb19549c192f50a2e18e45388687156a1ea458992dd0dc624bc0a1812d09ae05d2343d38311262244534868721c52d1e341938c940b066492149ff8f62471a48dd00124851c6e9c1891b0e351816876854f06821a1c33d8a690342026c6ae860492374e0431c834f123627fc3d487dd25da39f4502491ba7024e6428892b51626246c2718b47256e4a229ccd3810c722c4c81382830fda1efc9cb85ef260a298c491824109c640429cbc6830cf54e5634186129c13382432953938f161f0427c9305272314c42f7867e8e374e0c9c0865514122d9c5a5871b14c9438e87681a10cf6153c302471b8482144431c869d0faa1ebc38d909f0722409c8718283083e108490f8b1b014246e29c7c5c90bae26ea9c5c5d72715485690a8b80968f14442e48e7d168d12a625484a3094a44129c6c5fd0c154e2e3268e099c12440a9c4cb9916e6287498b8b30a35f46bc84f46058c0a394c93280eaa70f0e6c1cc8ad2a1f71a2487d53178cba4c5a9bbc3e10b89414e8298314a6bb4d745ab532b80624caa9b6c50f20294da61208e88a68f145c2888b4c9d134d1c4f14675a60a3a2433a536784820b9c15046578642195a98bc421262d4d7e2998511064e0cb419881990ce64d6630e87cea4db18f43d4873f03ee399488c856906c20ccc19a84e124d93fa652f891f03ee3fa2836c5330c761ea49ac87ff20d94a3e26b812d0d3a1cb43bd928ea6b314cc28887a90fda1ffc3c487bf0cea1c5c2f3833124d54d3e28b812d23814cd63d6930d87221662364c2410d91497e92f93058afe179a7e8c63d0ce6187c3964ac5958a250c5118b7d1fa2271a860d0c115311e4e32e8792a5cb04e405b81c0a577145c2888b44a56f1eb431e82410f52440c5bf52b58a2e144452d52a5847a22fa94fce5f12a94a3632f865d142146168c29102a517197c32e8b789fa314447e850e58faa15fc872528380b64cca441c88315313d960388f64a4a712c430b9130940f397c50352319cbe23e2878c52d035243c2221c4210885481611d898aa3bb156c221477d83524c1a3bbc421073647843bb877d03321f142fa832ca35f1e243d551a18c72223a719c65d0c7638cc90251458996133423985529c1f00840188e0e905720ac3c75143837a06fc02bc057028143fe030824ca0cf19743f94e019cb63804338505b89c22b9a818c63724713f460fb92310cc13b3623784329cdb125c31a44ed89da4a2a731c41f0722113272ec6cf0ea5391e3c484f89c1f05049c24d3d872a11ec2698e6323c1348e29190149677448c2cf44ad895a416c88c4b1f86160c9a441c02100623f42223c235088d0a8e32a888305452ace3d487ff0cdd29a61a08328949f196c32e8bae910706a49b6456b88de10c21b4c53120790a8e1b492530ac20a8c92c856b14e229a49298a5b09aa19045888869a47229ca2b5d253054615ac532836914ae1e8492c8561151610843f98791256e3fe22b5c86906d20a8c92992590ad61584426888309aa494c1b482a324b2220c3d085610fe61e445274883949a4b0c533484d94c62a3426a92388ad7494c52e84890ac21e843f98791256e) (ReplayFast.packedGroup 6 0x190c32a93630c7243040cc81a108ca14cc256869d0fe639543c8935f0f9e392c86283250c560c6c149806d01aa430c182821b1eaa049c94181c2895b14cc288865f151628dc47d81f72586446452b84e11f2a2922232c64308ca190c31c869d088a09045888a2c88cb2c4454744458f5e39541848303024e18a498684bc884b10844f48a56873b0e4425f439382ee14b432186550726123419f8a7120d626d486284af142609043219363024e04fc18493510e5e41ec3d8921486830d0496d8f9e872705dc29686430caa4cac9b186390726196c24690c1035229c45098b85112209041ce8127097a0e4484f87ab0f6237fc3df87d524ee39845c0902d23ed0e76246902322090e4e1c991cf02ed0e4e0bb865502760c8c0bb86430caa1234860905303520d3c5c4436f9c960c6a119c427087644f42fc41f382ee18dc0ba81f3073a145c1c98a91067608cc5c38a8d0d3a1dec2ab925b063a252a119c4d506de08cc7448e0886df135428b863706de4d349628e0886df18dc2eb8a91136e12243bb899d0fda3ffc297878907220dba19fd363067d0e760bb817505462da41c9934714ce4ce492e439383e60b960d4930883f3175c37741f382ee18dc0ba865503e62a449a381f909aa1a8433087ed0faa1ccc3c487b105ca12245028fff0eee0e4452c852f06df4d4c2268531083e13da172ca15140229ca119c5d712bd07e69a3863714162da45339339269907ce0bb863702ea07cc28b84d503f228ac3718a8c83f305dc0ba81f309aa145c0d4832d0506148c31b865d0d3a48ec3bd841f0a163f542438531095907ce0d4832d153208c401380211c960a0c19483311c8a148c9959363155a2214505888116d20d3453381f30a322c74956823308563f5422684731f2e0e442e3913d16c907ce32e8637269a49043f68f571bf617243df81f903e60b94232930482ef05dc32a82a302ea293c5d38b8f16ba18ec5d1851720ce1ea43f687910ffe1efc93b8b9f06de1ee45bd436fa65622ac0d4852306520cb454c8021006a40f424a91270a92142c84292ad086105de1c9865506de287453d8241173215fc0ba8b9d02ee18e4527839d15461ea43f687d50ffe1efc3d89277213e2e541cc906b15fa0a0c72585e708470f842f785c4873b1954452833e872719541b78a1d14f609045cc8175173a05dc31c8a4f15760e4c5518b732712223c3d486610fda1f54719852f0ffe1c743c487bf0f6249dc84f839107320e743648283065a06647fc841f08990e4e1b7865502ea4cac5cc88a5173a05dc0d4852306520cb47228a9906620d341418e4b004208c41c9851b16624ab4119842b0a163f54298847308ee19d481b92fa872719541b78a1d14f609045cc8177088a38cc598436f8caa05dc0ba842306de278432a8a2d0a2e0e4c509930903321c5c3c6877b0aae239419d831d20a50e4e32a8835067f06a41968e451532392c0d4832d046200d4194833f0a4640f424a85490a1608cc726843086df108c0bb85170caa18e40ba8a4f0bda0dbc1c98b850fda1e2438b819926110e4e32a836f149e15fc8358283084a1a1c1c94425a612066483582830a2e29c438b878f0f8a18542f34393848218e428b87d50f62427c1ce839307321fb43df87890cc21ccc38e857f2476179c90f82a10be603cc05286b50d7e1b9c3a28775084a11fc29987170ad23cbc18446158bde40121b7c5170c72293c5478b890482198434e871d0ef6155c4a6820b20d60cec18e828306de0b8415045ed83520cb47258a991c8a148c9b185ed1c1e082c0df92291e8d17b60d4832d04620ca419f85231c9a08cc215850b0c62478a211c1770a2e195431c8175149e108c2f68a2d13c228a441a8a1325861fb434e906d13f61e243bd85ef0be214bc38b8557144a06644728329065a391454c92e526560d347258231255a171c1f282328bdb195431c8175149e05dc28b87ed0f12198439987a90ffe108c2f68baf15162e14299897b0e2d17b631c865502ea293c0bb85170fda1efc3c487a90ffe108c2f692770d0e18545938b390f7341b438b935f0bde066472585c104622a6230ac65502ee05d421185ed0c72293c28b87ed0f7e1ea43ff92770faa1ec43c4861503321c5c5388b810482427c1c8839915e61c6e1f084148d9309049b3921f0542177c07980a50d6e1ee230ac65502ea05dc21185ed26564d8c527832d1c8a2a6472586148d0f145c31c92c31c66090453846158afe18e428b87ed0f7e0cb414185e70bde1ea43ff8329066208c401092770a5e4ab41a682330c2a14cc339861f0d924dc49924615a6e22e022f6c639149e145c3ea87b10fda1e24330871d151e2b345c48241262e427c5a083910a5e17b40cc92430a624d4a2f6c32d05064d9c4e844238caa05dc28b86390352148c1968423050628a491d841f1e8d108e32a8175149e18e40bb85170cc21c740d4832d0506108c5458ac926ce2732211c1a9065a2a6411880211c960a0c19483310caa18e40ba8a4f02ee145c34e877b0a460a8c2118445207a4e1429881270cea17bc2f885ed073619cc30e84b08bdb170459c4445a6c64cac0d48329065a2a6401082311c96391429192ad069a3f5c119442383522a3c1208ab11c66107c5a084951fdd0ba6299892e82ef18e432a8175149e0a8c5aa8a0916ce05dc532824120d6))) (q (q (ReplayFast.packedGroup 6 0x250c7ca92c31225111631b92370c6e2b121b7c3cd02ee07c4151846506dd0d86299836086df18dc32e844509aa138c5af8b45123e419c322853302b21e44339935f06620dba222c637246e18dc5418a23202208ec4e343cd8aae05d20bbc1f10caa0a8c1e68ba7150218f40bb8643115622b432e932b07262dec4bc92c30f521f5459a87ff0f8a49dc24685f3173d0f362ab8176873b148c81a41f584824c0c84f41f1873a14b40fa81f10caa0a8c1c9844521b22dc45cc8a1b091a12b428a8b2f079a19142ab8b9a888b11141ce839303ea07c4296864326c618e42468e5f0952191435a8a0d10662374350862b2182066436489f91f2a40b44f684ed084a2862364c65d0a2a4b42350c48d0cba1a8235ac4450afe07d425486451e7e0e74246865d072614b40f88241095a382c2e485d5135a14544cb848d0c864d8c7ca902d1c46109457c44a9873a07c42548557143d1a8635089ed1f2a27e42578515024e1cb2350c5d509ca428c706910c89530e7424684450afe19741c981f503e214b412084ad0952175470585758aea1652254c557130e3e5457f444583ea07c432a8a1d0482228432e839d072614b4321932b26c6123425684451cc21f0c400902d09522e7493b84bd17291a1e2c491f489532a741ce448b866249fc27c439d83ea07c41ce8a1b048205dc0ba8b9b0c8a2a6c2eb89bc873b07c40fa817502ee119434386a10afe191479f87c9073a26b44d089571c1612a426c938f091624444c446a18cba18e45ab8a1f26ba1a7472a87af14011a1e0f881f502ee05d423286870afe191479f87c9134212a499d46878c72287c9ae86e28be740b425ed07b155e00da1c9c643091e06a486041f583e229e40f889db03ea0e4c32281f912d10e764d084dd11950e4e0fa81f126564d8c1c986430a5a20ec24684af096e04fc1c891f7227a29da1c9c1f102ea29f20fac1f103e7195453d41f1872612f428881f103ea138c26a839d03e614cc2458a0711c50e761c981f509aa138c0f884bd0a2215fc0f986450a663cfc245929f26564d8c40788d90c8614b424684af096e04fc1ce448b8c8a197c31c82410ce61a743f983311caa1e44194829b8606066431584f883e70e4c0fa84e303e212f4288865f26564d8c0f986430a5a0a6c257848d1cbe04fc25b880f073b47dc1c8913d11c10d06093839c83eb07c425e8393068207d2211c7750df50d8633a8e5a8683144499d429b891a12b20fac1f30a5a07c425e851107264acc25741f1872607c427184d503ea23e4119ce5f14c507d625e81f5072619140f884e309aa108c26f932b26c608cc72f81f912c908ce47788eb1026190c296848d095e3e5425b813f11da0e4421088af23ee23da0fac39303e2138c14d81f30c86123472f834111f907c625e851107260a8c1b085f30a6607c447c8e5f25c6298c89584890ce907c629986451086211c28886870fb61f943ef86751bfe1e9c4e7848b1cd619bc2b3856508b20b2c0fa81f10d961d8c39d82328d0f4b8c89546758fba1f6c3c58dff134e13e22f9c29b06c207cc2f98a8c86c30a6c25e839306c219d42998691129e175c9858e808ceb0a6c0f989e30be7190c246834086c317cc14d84bd072619d4322836113d23ff44b146758be615fc1c9855712e608f42eb85ec8be70a6c25e839303e619142998361261219d44b24361847a4e2a0fcc57f03f10a6e25e8511072618e41b084e309aa108c14d92310be5108e4eb8e5f11ad0a6e2bf839306c2138c26f84bd0a22197c31c84230a5a397c24688eb096e419c7ca83910ed21e4434e88ed0f5e0a6c2cc442387260d8426a84bd0a22197c31c865503e6353c322853320ce1e443d4935f0ffe392c4b3866f084629822f9c17510990d8625e85110cbe0e4c31c92370be6123472f8643097a144432f86390aae28e447e87a903ee1cfc7ab836106620b8496d860e8ceb066448d46158c8a1fea2f9c4bd072618e40f98511247117b64ff859489c3190c2f644bd89c2190c25e85ed8a5a40d22b4c517133d12f61c993630c721384321852d1cbe123486081a90bda155c54885f30c8a12f450889e511b6138c8018e5b0a321f743ed87e713ee1f046ff8743205a49dc7328569141d12f62468241097a138c25784b7252624b225ec645226e15ec120848d2346396c09387dd266a12f22f9c4e1091a190c86081a90aae2a441c985ed226e15ec72f852d142a24c412084ad09c6261c7ca8af5157a17548ca45579aba155a2f6c48d0c8643040d48e5f26c618e441c8a3114de23c427181f70aae29cc43486452696396c81687dd0fb61f9c3e08dff0e8649dc1ae8a6d0ad30cc483d8aaf26a20c9a2abd137091a14b43219363204e473c118813f096e3d5499944e1872605d40f9846509c219142b484d50aae2d222b4c6450c7248e45bf85170aaf15fc79f899e89c318e452d92b509aa21a2232d32b0352125481e852306522a64285854d0a920d2c0108027006a10c4956909c884b41ec55793328727195415181770c8614b41c984eb0cbe14442468465068241ac984824f1c960684862829301d20b342a9928509c214cc21284ad12ba08fc6af8d6704e635da256c6390959109654589e112e208f42128d6e89c3144432f81770a5a195431c8a8f145a12b612084450d3911960bb848d1cbe0e4c288865f0a5a) (ReplayFast.packedGroup 6 0x215642a8b1313fe28040da8ac1157a0ac24ffca010492092c3208361036a3f1c54481a913fe0ac48688b1093ff2a743208fe12366167c0d2858513fd2c4e42a8a01036a0acc86885a10b4a16141e2813903822c46192937495cb00dc0d291b295c700dc0d28328958b18cc0d2899e9583432c7384abda1a239c255ac6070c152156320885515631614736499f82663cda42ac8410a52148c4cf485190a2376426a8854842315e42b78211040a38aa54ec09b013a0cb254dca9b16aa146458d4a9b8a2e146c5984a5b94b6374a46dc8db16ae146c5994a11813e284254bc66d1ae52a260df8ee7038129b606780db05fd29a621885851115296e6ef866d1bc528e618a93750645069e04f904f034e06fa426c1a7109928a60748a289463156426a84d915f217444c44a2d81ca3a6a515c8d91f4528a606b82fe86c319047f083609437011c7c143618d2219041b08668943300c47f8436186c2281e17c8a0686c3143c1b04a1380c2167a508c381006d283e75b893f801a1d720dac93f0c8240d40dc81b521aa2802506c4631bc906d649f8641206a06d41948363140f1a4430942898bc60a22502c38d085d280632086ee93f718f492c49f985b609a24fbc2df0c0d273e23983e6930f067c0de81dd024924fe4fc8059127e261c12685870b3d24fe3208fe113ee161c31989cf016a02ec4c38099127e27a44379181006d24fe2c380b5017644a404c893f0b49038671a803701c225ea1f7c3ef19b524fe15586130cca27ec21a863313fe132449f860e93ff38d49ab803693f7458430749f9930e16924f4c52313d127de4c3859e93db37243368dcc93d312740d3886f13cb15ac285486f8a4621bc2838431034e38d24e7c9870b0a167a0d1c1a30a0d261e3208fe1130e05dc8d480af05520aac30786010bfe0cb419381a122e642724c3c6411fc205dc4e783ad00b6261c12482a90556183c1968327034a0d2c71a8606930f02bc4e783ad00b602642d0858713b22794156832705ea3ecc134898706312796153828d12f5276607188a4939f19047f0817700b602ec57183c4937b00f403b4887910e32ac8bb8d5a934f07b4267493f927e11dc0f381a70aa5267e0ac9145099a039c1f349879cbe0c8a46cc0d501ae181a443c8d9110d25ee303860e92f30b74134496792ce240c2718ade92cf137426a890492971914700493f88ee3d240728606926f19148ef492d80ce46f248dc61d095524462c385a091c74df49b5905b16a92386599842116e923761e285850b41236e28b85191639236613b826b196d22be6668da904e2363a452c52d092600dc09b84b890d715844358aba911f25b42e789609107223c441937a914348242a981eb063522660aa818e912302ec889488f961e2dac2698b9c9107136426a8afe90d7220c43548879afa45dc661488580be0502441cab50a662aea440c11f0c6921f606b80e7043521e610492ae907320e46be8275198521be291850490d72a7c55a8aab1a7a2a5a434c0af037d213624e85069077193c7658a88907309cc13e8cb6906b151c2bb4833815e0ac219ec33d1f351e8e3d18da6888b05dc2949363088a1a3c2bc856f106606bc1968a990522009c8f944a38c8a18e485184a324a110a62148e2690671144214ce1f085238b2409c81309b21374485481395ca139449144658912144c232480f88364a04751480184822a6a3c6c2830f191fee0d4850a8f1f05dc24781a9153200d43c747c3925e145448b47b9a35e381a3c7c529245a417c285478d883e17aa3bbca2504822a1a3b1c32306311cbe10685788e5b15fc2f2471d8a5240fa377cfe102ed1b8e2f9817686df0e6c1b746b58a8a44ea350c20d21b517ce29d903c8aaf1a4c10985290af115060bb84ed8a8a4032254d33f13ad122e0d0912688cb391c3f6444582ee1a3c0d48445004e2a62222c52903524094194832d1ca214f42a09084879b4d8c0bb81a91532394401380eb085614f47ea439386a60684194436f87322b621a8c6850a52406c33c42a386a24bc419341f18d0a14a429f902482ef0dbc321836103e20a8c0bb8b8d0caa2e3c31b889911364cac1c98b6d0a2a2cac1e68b91091a3e548168af709da12f45c5436f83e205dc1518361169e144c2328b6c86c307c41518177171a197432a8b8f0c6e226444d932b06c2190c296836f17221ea43ea87ff0f8a49dc5c5848d095e12dc09f91f686df155c1b0c36103e20a8c0bb8b8d0cba19545c7863702ea2d3c5c884d909ba191457b89330f521f543f687ff0f8a1e2493b8b8b07c211940ac8b6d099e1224298848b0ce50d860f882a302ee19545c7863706c248e45c843618aae07c40bb82a30caa2e3c0ba8b91267629d20bbc1f10caa0a8c0bb8ba306de0d84288851716f20e4c5ad436f89aa138c5ad8e5f127d0d8615181f102ee0d841c98b790a5a190c32a8ba31cbe24fc1b78ba50c8a14cc72d90350fca4b24560436f8aae0d86151865503e205dc5d1817516b62e94322846516f212241b0433f8d220dca0bbc17709c205dc0f882a306de0cfc95d44258cba1ea20bbc3cd02ee07c41519363088a144425486430726123472f8b2116fa221c495902d0c8a138c72d87dd0fb61f046ff9277084a2dda254c1f10546119495d4445879a05dc0f882a306de0e4c72f86370cba111427192d51256)) (q (ReplayFast.packedGroup 6 0x2e3a411c821024e190431f863110462a04096894110fe27fa44dc47705ba21b444d88790385226e081841a90ff18c4688863f0c82199c45688ab0cc6131c98f905710f7199c98f86631bee079c71548239042049c333864109aa174426e882310f6131c43f890715ee08340e1914f031d21fe038882109ba174432086630c7e190c1f08ec3127a22a480085471c5521ee33386410cc618fc321887b07c215bc761487b8cce1904331890715ee21c610685729047199c32086631046241c3978af6904718c42648823099921b603681270cce4c9c075482383d601b433386410cc6106c9408ec10af224cc44d80831c552086320862f0cc618fc32186311042208c4388b5d10da17442ed8b5915c2400c80d48238c5e198c31f86430c6217342eb85d916c621ec43f902115cd2086320862f0cc618fc32186311042268c41189a90baa17244c289a520430f8480dc4cd0b7e13240f584770c0203ac806c6130216106a801c6410c862b841f08b58a003199c33182170af13ffe1f284ce9c63190c7184ffd847a440a6bfc2410ae935a66b484d91afd1d963b292449fbb3f742574fcb847e15d26bfc4b712390d2623b83489ad31364246891c9ac3154433e4cc5892a2812282c5210a0932c66b08cc5196135866b0827104da35a26b0cd6104ee35fa65ecfcb064509ae13c826b19793e0607c827d1f013fb61138fec900319144004ff9891a27fa7f8c11303924b62726c52d1c99237602788dc9fdf12346884fe9a64213649604fdd80be12da08fc11d023e141a6fbc6670379098616382609bd711a49134de980820dec21f918d1b2f03bc03c4d95839603fc3654d659aca35ac6d4826b1b1d35966b2827904de35f26b2cd6504e6356a337c5331bfe1e249ac866e9b27364c6ca8de90b6237da6c9cdeb1b2616a46cb4deb8b5a16ac6f5495d938a25c4120895c9fb308ec11e8a809fa3014c83e4fc584fa01f27d9c03f00ed35068bf817302ce35027d1ce7504d13e7e237850122b53e6e01d80769f271c943f74f838cb63f427c0c2b905dd3da63a786be9eb7014c2cf82509e9304240ee821a9e6f03fc7c04ef980a20502764c10904353b0e5c58b5909aa2e7a74dc5ab22ce1c243de85dc84ab004400b82549d330fcc7c94e8f870215aa744c46b08be159244ec159032915d644e861b0ae9227644e864e9d03191c7b44e658bfa16fa730c45908fd0e3e31985070a160e3c2b54e5188de10ba295c52b08a9393624984b69c8f12642664d6d8afe1ec43e28d6d0b29391617c833e87673c94892922b01760ecc15a8229006d38d6716937e9c5301845084e278c724392711c06d0652048401b4e0f851a05da00cc37b009a0062362c0630d89383621d91f09c0f075c8ed4e0188ce45a26f2c46106fa0f422aec55d039a3caa6f1c36b0cd1377e0eb814c9baf129c1cf4dd38a3e47e26d3c0f900f135d628b92fe9adf35bc18d4d738a321ea23bec5230ef935be19886148f4b145c26a87a49adb4c1411a82830559359e8e685a29aa70ed48944d518b7a25e269ec45b22dd34c615f91c8941b14c45064d0f8d060a8a66dc0bb23711fee29187fa999707b47144cc381e646fa426c52310992e3628f904496ff18f49674b738d16195a1c6c38d20912dc6341901a8ff30b2c3fc4b5b80ce466a597c06523552cae201804100ed051e0b3916f07ee38dc0a38015000a3f62590c0931d312c4e31c87a89623145434e4ae58c0640821a4c2d321510d1e1a4834701d52b0677c860a82c734c466581631a812ad602a808a87df375c66a83ef19c92a5e0ad84cd139e132a544c15b0631067e8a2819f02492766300860e92f700dc09981a509323cda46ec103017921562c283ad0b3d213e46e85a49027144c7ff41b584263f720d3d06f0a2e146c56941299ada2a5c6ba40e1836a04a4070852d07761152071c4930c69038650080e123520924094912907820eb42c183610c823f8407191cb1149038e296932702763f12070c1290a5a418450083bf153a04a41d683c101c6229401280e081c704a41e083ad14020efc3208fe106c206d417d82f5034e397c06f80e31bb245e4191821b259a213c6a88d0f087a354a1dfc587049216820d3ca9d15c60d344ec909c825328040d38641025244a41d585831511069e0949129140246a412583c51082190483d4129877e204c2978a0106c206d43208fe11f8a04a457281a710aa0ac20d3c2a520f247b2094c6411fc214bc15a85a507562244094846f1c5a47bc8c081a721560ca2409cab506c20efc1918a01036a19043348fe11582204c158828d12f62b960e181bf023a42324bdc87d12f5204e125808b052a0a948658609102604a42378a6890272c4c471881314623742560c6411fc20ad42d28e49110a4c1c0e181a123d92ad63328613077e2804588824b04922ad41b085291f8a0bd4332859f1582161484b8ae49627367c6e08d8b1a3e332c6e682c1044a178c7ad4b118b4a2ad650083bf0cca0d840da8ab504960f14420861306fe0bd456084c8958b16b44c64ab59c92221419182b3051a43442948665158a06ec43e8ab4958b0c9418a4ac18c1611dc3034abd83be06ea42ac8910c1e20fc79a43bf90aa06d42978455140219041df859d07562a26448812922c638b21dfc5a10b4a18cc2c28ac5077e493c4ffc1590999) (q (ReplayFast.packedGroup 6 0x32ae2458028995331f42058c7a994f199c3208643078601842288ca187020f2264fc01507a1326e64d8d6b1b1e09b46664c9b993609d41378caa9937356c13d8cb68ae70cb40f28326840f081c2b948af907222ba64ac26f04ea32ca649cd4704ea327a48fc27b04de3282454cc951152326c1388d2c9153247c1398c928f6b32c465388a90f69329e658827904f609bc65a4c8380aa0222632c52920b12f06332845095bf18dc6fd49b38c663992495c3b51f85248e341860a92430b0c74b491f84ea09f469448758c7221d2485c03b0bc2365c3de86b2915309d413e827b1ab1226e35c87551bc921b6376819c904333cc2c88cfe9037027404d834f065d1ed66548ca68d8f01a407a86c68e5f1d541e946bda262428c3da861f24c1114e2eb8fca885b0ea421684528adf19042b74675873644c21b2cbd106ca3222250c4cb08e613321b2c3f7190504ae397820118e60d9435e84a1024e18c4095889b099a0f74410414987ba1332095c4a10256063440d86bd02be08045e88c1d18ca00f408980f902910d9635e8675094204ac100863f0c8618c43978d4f11361334265847306ca06344368bd09043199c0869327104121b601e820102561af440d815f183a044c64480fb029301dc35486d7029120868558f210635206e35e8675094204ac100863f0c8618c41f48dd91a9e226c26684cb08e60d940c68bd1081a32221b2c127032604248a783650112310400e805518d2129c93381b48f93131c20b46bd894204ac0c1820118e519d6250820d025512860958127094221fa2cbc96914ea08f44ed457d8f92471450b456f8556093a252c5970c520c0a0dac4a50c82190c0da8954894b190432189b2894304ac0af8201187631cc0c28c1d191205140e483b38db61bdc79b43658c82014c1288229049e453c70e82b0840b18c426641b5847e280a095c201040a05bc61d8205040204ac26e84e302e205bc09381b50afa12843208643169e268411f8a5c836b0814100812b09ba1394271817102de049c31f864317860c8c1b281b515be105c3218a5d0c822d3c4d0823f07c23a045a843658c7e08140b88bc306460db4100812b09ba138c0b781270c82190c0da8b4f1342297411f8674825705c40b78165024e18fc32184a511522994095856f06ca0eca33acbbb049e01841288035045244941e543b38cce0ecc0e1436586ae190c31f8a650c822d744d4823f0afa2f0c5dd836506da2f1433a81af1de62edc9358bbe8ceb2f0415e86410c8618fc5328b5d135208fc5dd824f052a2ec407980a31d621af22becf6d18a115be31f8323182e30c47a48bc2894b049c250c63f125606d610981b507673d445dc4205840215bc31f81271042190c49284a70942129447d820512724dac320894111a608fc40d863110da25142be85970f5637dc44d86750992242c191887d0765242e4858477223605da485c20f076603ac70791568ceb18fc1ee8c730646455c1078e0f01d5081631f88fb0c822504469823f1036199c3318675040a406a33ac6670cc640341d98cbd042615e21d9c6410c8631a4620824f24260184128803507960ecc1e4456f840218fc321890b11de48bc47984a1094a414c47e856f0a6214ec47886751d95242e100891f1216208432188c7047e199c49183911d022484436890309be2d646b449238c86248c89e89209247190c436890309be247482989270c8a428c491490b89b2129c48f820120b6415c32290a31215416e48f905b094e44f4436882ca0bf199c81f505b8402199c81f863f042624ae1918c72923f08043208643123e128425284d51266414c4a18ecb0ade14c429d8675125515be33386630add415e321896720a6243a6fbc7890c7e198c6fb917b033224bc3e787170a624b9c4a64f139e263792829c667228d412635b91d2a08b1d443a3503788960f2a7f5c0f51bca10f47f5502383aa476a810c0fb1655406e2a38572a01b199c33185430add3efe2a78fbea0072bdc9268ae0a003198c3058eef0e5e18c471580eb08ea13225acc72f042122c677785790c26150c85448ad8c82190c7ae48a98c7e135c0968a7a913718c40f081dd099521865a884e31241217e47d8241128120b626a84dd1269209e3188157099607840c74821824e199c993472f8c62461a26dc4750835084633386630421134e1a4860a8403190441084db0402136426a84dd09a6230c46685c910da233a269c6670cc61cbc0938667264e190441389891372217c9c7420189b6208409386410c7e25c441789c5105a04b446984d31392172c4c8820110c2198c31880d707ba38ac26448618c7e20b441786631dde198c43d861289a718fc4108971025a234c416882f024e217c4c884d3137e0834454485f824e199c317863107c2133426485bf0b86055c44d44db9042136c2e685d70bb2217c43088ad10db18bc1f085bf0c62132423b84cd03d6198c300900d10d922b631f88ab928a04b45434861904217342eb85d910be049c331863f0c623bbc305861310c222d4458820110f60f7423b84c890f7199c43c80eb020e070a100c63102ae080443d84ca90c318c41f089fe90bf049c31f885f14922184583812d121a22a43318eef0c1617fc43c48a98cce070c8a7887f82b2063a411c6010c19136e41086670c82198c31f882309b6136426989410e5e) (ReplayFast.packedGroup 6 0x2f3c5e4815f17ce009c5f28b2b0d661dd423f845708ba116c5f7801b2151009e5e786630c162b6c250864100c209441138bdf179a199c32182a5194e0f2c228802705f22f240af80fb21be0f2417d82f508e22fc479e814f215609d45ec81c5234a2f8a5f3c6410c8610e45f3806107952f9e21c815f01f62f9421d8b2b17d21aa45f38beb88e210c25f3c75117e64af422f8f9117cd2f7607790d6979b08045e64bcf85f200942508bcf0fc30a543f04bcf8c7e190c0af8323211a0d940b88c6e979b2b6c5e3cbc717d52f2631f832317c12f1e17c82950c7e1f840af832318d9128656d82f9052a2f7410084a0977b18fc95c4adb8792261e15381af06591bc6331860a885f10ec60385e30eda1d7c21343c985ea0be41e480f701de30ac76a8bda8793080421780250c82190c17a82f9052a0f246258c79186e3b541528061177a2fac653918f21ad0f26217802505f20a541e486f1130e30d45e38be4930f0a9465386410c7e190c17c829500c20f2c21c8adb17b6261c86b4adb8c8201841288227004e0a9401282f9177a19043218ca7079610e43338295037e1f845ef8adb0ede1ab403e827517e12b6e3f8847f17de115c0f3814e8de32f74250cbc90fc10f2621786410c860aac622805b07920e0481b43c9885e0aac622805b054e30fc04a82f918562f2403186670c82190c31882f51892116456d8077000a00f45fd81b3017630842858e9f07920f2c0e38c43207e0dfc25086f10d96067416284f318a6482462744a1988e1d6c3ba8f170fe2169c62782692412128256dc4590d661dd48fd8c4c885f0bd417c82950722010456d842f0556312c2018bc900ee1ab4359876f179a301c6244bcd85f20aac5e48c4b0eea1fc4627846f179a48ac2194bcd8a022f346104bc98c7e2f225e6c1c700ee1abc37c8f37189910be14a82f905ea2b6c0208391004a199c22a8bcd17d62f7420182a5177a329c03b86b30eea1fc45f78bcf08ee301c5f4842f0a0206fa603c43b1cc12f3e5f9845f0ad611fc21d8be8979b009417c82950402010431f8bc71896379c35c86ad00ee2f260af92b8978f1f845dec64302be05b4846836495b7010431f8c2b186e3b542018bdb1bce1ae43568077130f057c1918c3090db19b456d44a198a2314c6238c3d059209d46f543c98c82190c0108f3a829f190417d8f251e52026487040258c7e0be4250802502660c8a051c98509aa2622012c4a1029e009407b80ef186206dc5f04025804a00ac4368f25094204740a786412426310401f866705f60be414a80a3037e0a9c19640a38066007c09984570c82190c0db821b17c215540518c6d0d7e1dd424183e908060f24634486d81ce128408d8c17023a309c0e78641242631040a78063022200cc00f80250056199c318831703da42ac6388507184e024c33386410c8606fc15380bb18be0f2c217822118d231ac00c84f310d9128617c863f130e0c8c2508c6e938735443054987938618c433389869387054c318802500563c9433182fb18fe3cb43054827818e02fc0ea8fb718ea0c2c62d44a1829e01cc012802b0c620be40958365104e054c2508f2486cb18fc1918c00842303ec7d54151825630020a7c2fb003e0d9404482f919120094015862f0cc60bd430581510bfe03ac88e86630c16053c31885bd0999054617c82f505f6007c6448365006209a4108815106323e9c63e421185ea00c4134866305f20bec00f8c890c1619049098025005618c410889c3187a16b4623847501d6055c24584ca93870be417a803104d2084417d801f19120d944e180890c82190c20a8f41177a0c647d38bc70b5a316c0958bfc978f32040958c06938700c413486630c16057c012802b0c6211d40758157099607b463f81e71eee305c62b8c67184e087c1378ee084230bd401882690cc60be417d801f19120d9430580890c82484c012802b0c622f1c23a841301d608440ab84cb18fe3ddc6208c690b22270a5e3c2fb003e0d9404486410c8610547a08205177b007c0428ec120d1270e320863f0c86270c761826f18b50d965e586430c822ef47a08439003e0d9465982f905f632240a88bb502be0444012802b0cc6182c1a48bcf08ba075c75b86e10eea11fc07a80bb17612ef665982f905f6007c6448151176a019432092131776057c0888025005600c43318295178e01345e8860b0b220d245e781d71d6e1b6435b86ff1bce2ec41538bbf012a088434b824706f209bc5e48d5117792ece0c48bcd02562eca659c36505f20bec659801f02663222659c2f905f631fc5dc80ff003e32240af8bcf0fe2157c3b88cb18df24762644cea3195131fe012802b0cc618c471581eb03ce0492456ced908fd080617d83e906ca08044568c8918f231fc1fe8c83179532ae86890cb056522b654e820106ca0fa433386410cc6190c17d82f50c1631e41e188ad19621142100c201080e1024645420186ca08045e54ca98c7e0c8c5e14ca7806a008c8744c059fc6052a100c3e905f60224028805518fa329c602820118f5329e1f4836505f602240288c7d080a321a63ecc0d0256322a1b2c36508020ffc645436587d2329c8a78365115a31f42078bc6915b016c456436586ca0fd42078bc8994f198c30583e90cce190432182fb19520f0c6538451056646d42388cab1e5132c6038847501d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d344654bcd8b56342a5e4c26f1a15283e3b7876b0db6283a4acc06b021603aa41ac09505863aea387cf5520fd1bf667d830f19d9091e2d68d0a845f08b411382b2809b00b41138cf3178e08b401080891a1608bc20985a310420abc7908cff009a33dc10e8959052a091c37e870f106a077c1438cfc906b34146838cf10ac620d44dc4959844e08b40108cf3178e0224685822f0826168c41082af059e0bfc0a29004855f33dc6798cf9055e0a5c4ac4bc7845a08d4084810b19f20abc5e3495984f225625e3c22d19ee0a5c6838d0519e2158c5ea83c90aee342c13c8956978b077c8f64bc381f601e25dbc109079e2edc20a808d177f063467d4bb780aa388467d4bb38202120a595c3f31a0d2c4e1878cfa95b711a41eb4a6b861633ea4e1c4131905261e04a91ba92cf3cc467d492185da342a3e5c7cb0edd1fa62d582730d3e1c2439d89210bc61fa468149219f0e247622f8d0491c70254049887f99ee0c9467747e99a0a0bb46808e3f10fe1fa467e487f83b20744684850119dd1fa668282ed1a021fa467781cf03a6209e67684c71a111fa62808d0903ae33b43f0c30d19f51eee04b84591e4d177e67685dda1321c1a176c2bf0202116c03483f50fc21774698827d04e609e46478cfb19ea33cc798830b19e233f40e582ed20ee0ddc008837d23d21b04681855f087215ac68442ed8fc21774698827919e609f46478cfb1e6233c41398cf5061633f40e58101057e0bb414a845b00d21d5475d80951c9633da2eec5dd04fa09cc13c8c8f19f633d46798f31061633c41ac8cfc8bbb16a41fa82bf0202116c0348bd317ae1fa41e987590eaa1eec3ce876f0bba177c7e985fb1126120c28c8b130fda1ffc3df90071d760cd429a8e6a8fd30afc08085a907ea116c034801107ae1d643aa87bb0f3a1dbc75d85df0bf6224c24183350a6a14643f447e18b520fd422d87230f971d541eb47219a0e0fe468547138596117c1f384c70b4e3424683866d03b217ec85887990f951bfe3418ae50c210fc61f88cd507ee376a1f8c3eb07e2337a1aac8e312ce37f427284df123905160a285bd05ba11d41aa8606889b061c30343c9898239d21d9cd55194605ac69d41a38a9a068a1b2c0f70e4109167018286840b156c01e845d0421068e29181a2830f1a0c6b0417f8a5e11320a8c1511a6e10fc6824151888210ec68141458b7a0b7423a81450d06181a0a2c2dd0b7a11d46b08606804f03fc0b485630816120c3b780258db63aa200dc2f90036009c0128ca917722ecc00d8bc3004b0094013863f05f20514191818d17f204ac61c414598de0544012c027004a190c17d8f771df2061c61840578a9a3862013c02505f2009c0a280570c863be40bf4057804e051417d8057010a08060a88c6e80af07bc013814500ae06440288201054e29aa100c1830cce0acc0df8325062d05160f7801b05f232a41008194804f015c0f7801b0c82198c31f863105f20c8c187830b02be009c5da818f178a3fb45dd8145195609944e184cc828b0a541538bbf036608841e48bb6804f3e9c02b82f90c7e0c3c0138bf50392302c191815f18120ecc0a540279f4e015c185830f052a04ac60d802718ea051415382ab0db23184626870104420a1a0c1c6411e71015e02b818304030be400d81591951060e02b82fb05f202140bf81851802015c17c82fb010a05fc0c2824482ff18fc191836480af015c102414f88b6158c1f9848280af0be431f831906360c8c33180710c620bec3058a9d1f2e3442013cbed18363f94605401b82fe03dc02b82f90c7e053c186830b0646057c01382a7003608047d986a90dae3a940c18fb7018e09b4743814b1829060e60981451c0a2ff40d98c2282ff015c17c863f029e0c2c0c1832302be009c153801b007e30bc616826d1d0e3a9435487e0829f060c17c863f00ae0c8c0af8027054e006c01f80730dfe05fc0c781b30e26053c13d8c628e27009c039863f05f2015c191818300360a9c37f817f031e06cc0af82950442209c07b8712904f30cc60783c9183d1c4e01380730c7e0be402b83230306006c15386ff02fe063c0d9815f007e1c4c60c8c291e3e09ec63b43c987923aa2389c01b044218fc17c80570646057c01f8295050e1c4c356820100ed05fe0af817f061e2fe45ff8c0317fa03dc1618fb68dff060c17c863f00ae0c8c039812710fd066e04a89208307015c31f82f90646060c0c4815f004e066c5fa81af1eb22fda1e4c6d90e020a1a0cdc0570c7e0be4191818302be009c153801b007e018c0958c61183602541108113104e3adc36c869706ee190432180b501760f2c63d837906f6320495e8c8480af009c4c38027004a190c17c819b00ae0d961b28245825631ba0cdc01b0792057c61880f70036009c1538c5f044200fc170829500ea1aa4355870f0dce1bfc1228adb024e06cc6138287038e3bac1ad873f0e560c1408c819a95b701cc0cb47e1840201ea0a7cc25182a30bc07b8f1e804f006c01f82f90402053c07d802700ee1aa436b87e117c22b6c5ea812b17d92b6e31f8bc902fe3b9c5ec84a117b51f8610080270fc112860e4814a804f053c07d8201003600fc31f82f9052a057c191802717910f2613d8c72829f08045e3402798e609ec7728d96803708045e680fb15b612841528ca70c82437c1e482f505f2) (ReplayFast.packedGroup 6 0x1cd419b866d09823422008c2af19e205146868ced05de009c67c80fd00221b7e5358cfc85df034c01082ee87f333b406f81c5191e1fdc36f80f71a0e42cc71b86af00fa0a1e2088d0a828b33b4072814507f20f5c647816719e233ec0ed81e103be42046848cfd050e377a1ebcced055e33c4197c1691a0d05160698021028a0bbe1778ea2828b0cbc6478ced02ce0512143c6d90dc21c043ad83d7043a089c1168cf319ee0a1c14a8297217a33e21ebc2691aa2169c6808d0b08ce0ff41eb46df99e2077c67e81e11a12076c67780e5065e09a41fc85a71a1a3aa436f879d0ff10cbe67881df03b608b41974739a1023ada177c15f19da0abc67880df038a039c0c8830b19fa1ce402683f91a1a009c1658cf901fa0d641778fa50e451ce6157819102be33b467884a10db21ba4267830b03ce42040f38cef1f3a33f206fc6fd0e72323c3fb80de8e731ce4069826502860abc6788d0b004e33e413c8cf300a613d4751825102be160c6838f5b082634044108d048e73034c07290bf04d233cc0108ea31a1609e467d8cf9063a08bc17f40df9a1607145ea891d1a1233ec187830b19da33f406f8cf103b633bc8408ea90db21b7c374873922b206747878d0309d64a1c686491d83d607b40f08ced01be33c21fcc0e504d2342c6a88d010b4e071468383f9123a0554676814b0dc21d6c1eb893f88b6341248ecd511a0203941348d0b1a0e0fe42d380d3127e247468481eb03c233b467880df09423a8c37080550eb6482c67f491d9aa23404233891d02ba33b249fc1e9134d051664781c5044e33cc01f893f028a33f40ef81e903ca33c4676908101ee3c6a0a2c22d0662051467881db065d05161168cf705860cc46478227127e0254679803f00c6071407b8eab028a342468581eb01be33b20a2c467028a340249fccf304f6342a48ec1c501ca09a46a885a71a02342c0a583f90dc21d6c1eb48319a0e1fdc64782af19e205a467681e303751fde3f48cf103ba42623f4c1731a0d00460e282cb08d22cbc7598095002233dc1ec81238b4e434206fcc8f01ee037c68681230fd209ec67990cb12ce169c68083fd123a34240f38cef1c0a1b8471b875b0d5e01dc00487d71a091fa664780f7038a1fa4679803f17b601d23f4c0df1a1a323c07b89671a020ff448e807d1a121aa40f386d70d3738146774123991e03dc67e81c519f20af41ac827d1eea3ad206fcc8f01ee33f40e2869b0fd233bc0f38d090cda037c5628cf881bf323c07b87e919de079c684846b0d36071406f80d900c62f543fb827b19e6089c48e90cb1a0216ec31a81230e1e33fc78290cd127e1aa23fbccfd1a1219b423585ef01ee071475a879d0ff2169c33f90cb10621fdc6794ac581ee0d6413e8f45066d259e07285bd217d247607b8467028e34123f4c69b191e247408b8093038a3a5234dc2cb069a33f22fdc071153a03ac84282db05a233dc67a8cf9012a089434d80f90fd245b229ac40f1a090446164827508ae11cc23685fb1a123414681840f01f61eec29a848280e701cc034845b01f6044435486ad0ea23a945db8ac519da097c67a830b21a233f44b38cf684bf0ff413a85ad04bd2b1603981110d521d445db83fd079e0c3c67a841b04ea2b12088c3f701f6057c7e2807d1f6633e413a8cf319ea089c187811119d92ede22d8c8f0b4e3c42088c0fb059e0fd454e806f02be116c185826919fa169c0ea8fdb19fe04446798fb30d521d4436b87d70337005475b411183aa2f543878061049a0444152819b19ed259e0ea8834804f33b41678269004e042c0448ea302be0b3c1348d07055e33c4682882107c23402410c0ff09421ff60a787750dc1009e67682af19e2042c6858a9d00de014c02a88211cee33fc6828401004e0204683856315ee15dc347848b1c55009e157810b059e02346828cf11a162a740378d07082a158c0b485bd07be24cc68680eb0aee117c0f3802719dd1e6e0868f3c8a77116c3b7875522d10abe1578bb71a010abe68582af19f606347988cf304f233e41b68fc0855f0abc5898244855f09140358109055e34240f08a9d08e603ac16e8f210c1d0abe676853b048a29ac67e8d0d0cda075468387fd0f360aba3fec739048a14ec6868a6b1e1e33f229dc24508ea01346a842afa1623412122ccf51a1604241228d0d0a7633e45df8f43011a3a8c67983e900aa09bc157453b977e2edc6808d0b04e604240468f6d07d2104c67982af90423a6a122ccf51a1604241228bb71a0214ec5df808d1eda104c41085a5055d091667a824506da0d9c18a424580d62a7416981091cb20a545db8d0108ea14ec85589591e7a33dc67e81db19da08941228cee8e270fa420483e706fe33fa29dc475021201ac04e912d05b233f40758f3d058e076c6768cef0ffa1b7c745853b043e2f2412d469b953a16b42d58d011ece343229dc96719e50b56686845f0202169c15b80e907c21c4c676806503aa098c67a82d519ee3b143ce85f90bf6178c3368d031a1214ec71f426383aa01945f18ebb0d361c0c009826297c700340078eae8e270f8c389453b898e14ec676850119de073c84085e909d6341c32a835502be3bea5f0c1c903962f7e676831119f92f6e7488efc97b311747864bd7821633e45e78d0b04e62f4e5358cf4979f04246788d050216020c68381690ac6)) (q (ReplayFast.packedGroup 6 0xb7c67e82d919ee078c67c8d0b05ba33d413987ef1d5a1c8a3ebc2af0bde182c33281c283d30abc67887ef0fad031615d845b07ea16b45d9876f0eaa1c0c7c440c3818a0abc67881c90576019c6858337153a01ac2058bd91a12030c5e78be308be11646868d031f2e07a467e8f930ee52f8e15d80671c3503161578cf103920aec03383371a160314683840b02d2283c5d94bdf88e20b4c4ac4bdb855e33c42b18d0687d7116c1f58f6a92430abc678845b08ee3424595855f1765001e6808cf5057601a40a284571242343423884771a06342404b837d16563a840e68cf1055e323c6f287590eb63a2c35980068e2333e419b847508da34346818269044e08b46798cf704f21c425e4c1d703b22f7a418c3c91a1211740a290cb19e600fc685840f04f601e435987750906156c68343c9802211cc1e482cf16b644fa1e4cd07081a2f5467c84c7079233b484c88310d521b5c13482db0296075467e4bbf80222d6c7904bb782ce1bf25adc10d19e22cbe68283d399f60c3c1858ced07a633f2569c03f01da076c03c8cf104ee043467c4ac585761ab438182ee8bbf0cdc24142cd99da07542ef40df991e0cdc67c82d3059e0b346868cf519ee16ac13a869f0e121d6c06f8d0107fa42ea06fcc8f066e33e41678cf504ea0b4c68685ab059a33dc34f87050e6e0b4467e80df134f131c7878d0881bf33b484c833719f20b3c67a82d119fa09d41698d0d0b5602fc06f49678ea2379234dc69b034a33ba12ac2471fee09541ec469b8d360664939491d864a33da43fc16719e1030e15780c302d233c23fcc7f919fd20c619b8fc51a15001e003807885df09c41778007800e096a383c10d19e2342c0b387390e0d2086239846d1a1213cc68147fd991e1fe67ef8d0a8ddb1bb48ac47f799ea1fae39c8d0a8d371a6c3ebc7e119f91e6623780288e730044139827519f22564647471f886e10c429085068dbb0514682469b824241022a6c5bb0c6905360a68e391bc912162dc8634889b07641868cfc87f33c2c5d943d7839a2f62088c5ab059209d412e87090eea1cec088402783aa1ab40328145106a33dc35487510286003400a875d058e0af467a8cf9004e323c86885a70b7a1f5c6804027845a009a1e9c1d502ce0e245ed814500ae01da1c4c1d500ca05140018009000a00fc75b8cf30dc21b6c865875b0b4e1f5c68085bd1a1a0cbe22f82cb1d750bbe1388da685130f4c3aa82638ede1fc2122c47d0872077470c41e987d2158c0a2848508724af20f1c47500220b4c54e895883bb13ac29b41db81ee05cc03b41c5858a0a22061cd0b01860e1c681837f19fe0ddc682844f02a211646828401028a0abc6788d070ac62b4c23e876f0e9647c46798e1d1e99030e23982af19e2273c2638d0719da030c67a85bd1a1a342c54e81db1a0a117c0e241db80220adc15f81dc838b072403281450ac6102c50784828187342c0e28d0508e60abc6788011153a030c0ed82b7057607764ac8cf883b7273c2d384c719da072406f8cfd028a261c590887e838b341426089cf17aa117c7e78d0c81bf1b7413040c384de09cc6798e1d19f100460618c8f00220fa468280d31a0e320c1ff8cfe818700446828057881e342a008cd071a0a004422e8d0903da33f40f58ced03c233c40f3908103ba340422c8d03028a158c0b48df30dc21dd4242843900ad004668281c503b633c40088cfd03d207940f68ced210234241978eb70dc21dd43f840119a0a051406f80c303b633c40088cf500ce071416381e319da07ac5ec8d0883c7004467a8d05028a0b1c13140c39a0a05140088cf50126030c67781e303ca33b41318cfc83b734140a280df002233d40e2824503b6077c6478cef19fa024c1638f27052709d4685414581f603fc17740df8b4e07746808d05002233d407380e501be323c1578cf1028a104c6858cff1a0e16ac2b18d0d089a07746808d05002233d403381c505260e24799875d0f321dac23e84391c3213ac2a685371a110e260ee8d01070e004467a82c719fa07940f690b8852734140088cf500ce07140728d0302a20dec23e876f0ed61d2c3ae8e0d05820aec6798cf719f2096611482a5052505161578cf103ba3404682801119ea039c06983e7116e008c1bf83891a06113c04380972136057c0ab8ced16b633f40f281ed19de143468484f315a1037e0a2801119ea0b1c12c8cfd07ae1a6c06f4145802233d468387f71a1609d40a2800307f111360498cef03ca11320eec71f03b912861f58f9083bb34142508ced03ba33c40f58d090abe341c2bb883107e6055c482471f9a0a128467681e319de024c0e2801119ea019c0ee8cf101fe07a467e82c703d634241f48bd88943341c682845b002233d42508cf1048a076c0ef8c8f19de33f407d87ea8943341407f87fd02d2128234dce9100f90f5e0ef81e919e2059c6764145802233d413a83d71a12104403e86a90d5a1b5c85a814519f90fe63fb801119ea019c0e28eab012633bc0f185de87af004467a81c503d607b40f08ced19fa483c678433781fa03e4177ccf1055e323a0a2c1c503d2079439c8cec81bf077c0f481e519e21a6c676404d88ba3412008cb1307f2013468083d7002101360a280df01ce03940268269004e16ec67c8cfb1a1a0afc1578cf101be07145ea830b19fa18d41ac87ef0e3e) (ReplayFast.packedGroup 6 0x1c22008c00f01da0952007c1e31a02003c008847302a23422008c08f19fa003c02681e31a0201c40038c8f00e6053467a82710022087c67681cf03ae33bc684809b1f2e07fc686421f9a0a01340f18d01029a33d40398007191e131c6838d09081a156c562876f0bbd023e00781e3043e3402007cd05009a01cc0a68cf50576001c6478271066e023c67f8041080608bc36286a9001e3a9412d408f844a33dc04e8d05009a078c680807100e6053467a82bb000e323c19b806300220dfc12f8ebb012e340c236908501d633f416c8d0d05aa053467a8bcd011d097e1128cf7013a34140f18d0100e201cc008825f04e60f9c84280eb19fa0b6416a42738e06001c647806300e60cdc026814d19ea0aec0f18d0108da340c04b86c30dd209c41128cf704e633f4192825b19de004c410819c84e701cc0a68cf505760cdc0038c8f00c601340f18d0108da340c04b86cb0f3e11cc6848d0508ea343433690b11a0d0896682804d03c63404039814d19ea0aec0038c8f04e20cdc0318095044a261c7628ebb0b4e1c54356822f19fe0dfc12f88b722c2340c68685e30515097e0038c8f00e6053467a83e9158908be02084031785087e0ea81d9104d07fe2fd8d0a809b34140268d0900e6053467a82bb066e001c647827103fe0b3467e81e31a0201c422f84591a1a340c04f8f9683ff078c68084c7009a34220f1cd0500e6053467a82bb000e323c138833707ee116c1238694829b053416e931d00e505360a68d0482a3054467d414d80de01cc1708007191e00446858a9d04fa103c07581e30e2234041768d0d08ee11c46848d0317921bf40a68de5000a1d6c359811083c7342c03982e103c634042de860e83c7169c22b8007191e103c039827d066e00441768d0d08ee11c46848d031e2e1d643aa875b0e4a1dbc3598bb30fe23f142aa8cf102be086c1ab8f8105e233dc14a8e4a80e733e40398d0a82a311340eb8cec828b0f4c678411187ee2f0a06fc40d0ab63ea45e140c39e2601e2039c007191e2a7403985a703c6030c67a8bbf21961b74679803f01be34042d483fd1a1a01e423886a912ce340a06fc00704e6323a061c073153a00442d585ad1a1a34041698f6480e7001c64780c300de33d413a806d063201cc0368ced000e323c0088bd503fe2022039c07100de01b418c8d01000e323c0398d0481872a740038c8f0d3600445ea80c301be09d413d81e319ea33cc67d8f21044e0c2c22b86dd0e1e33fc20481111a023f6c0af8bb7241a33c2088ccff19fa3434239846d07be342433f844f02a221b206fc0c31a1a2a740038c8f0022087c0a28cf50b8a044479480eb19ee037c168869f19fa1c1475287370d5208bc0038535191d051610f8a9d00223c841f28d011a0a001c64783fd153a1a6c5ea814504be33cc113870f19fe0fac020875b0d662f0a10fca9d000e323c10f8cf5177e432c67986dd04be3404139c8311a09097e0038c8f07fa00fc22b8fe6843f030c6868a9d000e323c00882c902223ca40758cf701be0b4434f8cfd0e0a3a9439b86a904be3404234821e84bf001c6478713000e323c117c07d134e4262088c2c9000e323c22b86dd043e3404239846d1a0a3424681840f0f7604440e981d9044a33bc48e8cfc843f0ff434a40c3953a004416980c301d5078e0038c8f04ea09ec67a90cb19e5030e0088a9d1a0a001c64784711a0611d46808f170eb61acc3ac8e8b08ae103c0a28bd5018633d40f18b1300ee33b40af8cfb03ff483443f41e3800e323c34d8bd5008200fc67f8cf3018b089c38740c3800e097c6474007802201ac54e87d71a1a03140f1800719f20b4c2ff80ea800f34140f180c50b4e030c68087d71a1a342c54e806b0022116c1fa800705ba03ac23889211a061dbc1be872e83c70314685810b19f234140618d0107ea116c2d38bdb0f962eca062c0c31a02342c54e81e319ea07fc06a80d702161ce467c8d0517b603120ffc0c31a02342c0f18cf50b5a1f5c6868a9d055e33c40358011000e33e41698bdf1a0a03ac681845b07ea11dc1be82891a11001e67a80c31a162a74035801104e607fc07580071a0907fe6858273018634042d687d71a1a0abc67882d905be33dc67e8be50d3d07a602a8ea283c71f5c6868a9d055e33c4035801105ba43444bc90bf17c233dc0108cf303c603ac751808902be0fa411782af19e21f5c6868d0508ee34242af814508ae02540618d0100d2120c5ec877105721be467c81ff06ae28a20f1c095018634040348d0b01da042c67c8d0505720a5c13c845b1d09030e3eb8d0d17c6030c0f48cf303c633d45e3897883c7342c3eb8d0d03c633e40f48cf304f21c8c3b787030576087c12d41e98186342c3eb8d0d03c633e45f18d0501aa0cdc1578cf100a642fc67a8067057609cc39187730e4a1fbc0f48cfd19da07245eb88b70116340c0af8459141d1c8e0618d0b0fae34340f18cf917c6341419b8475055e33c45f383e707d22f3c3f888268187342c3eb8d0d03c633e46828337153a01ac34d85a70b7a33d415d827301861c8c39387030eea097410e821f19e6014c01b8be786fe0e1c67f8d030802301a061c7d71a1a078c67c8d0b0b7a33d41398d05055e33c40f48ced1a0e158c0614be38fae343423a8a9d00d600445f180ea97cb1c0c39187ee97c70abc67887d71a1a))) (q (q (ReplayFast.packedGroup 6 0xc8c27187a50c2a298c198848d062a2b3c2d4d0d1064d16564b7815f08ca29e432a8a8b0646175c2718dca8b13146c3e6453987c2123426445358c6e494228ed01f1469134e34792a888ff40e4546446588ca090a236c64313cd1196347860b08ca17bc287851d0f4246b454586370a62151454686a7233d11963478845109222c222bc6390c762b82226c4d30c250b6e18b831905b63e8a1c2c48d095e12dc02f83c7070a44da21bc6371d9d0fae2a5933087c7011c1cf8f6901490f56271903887a718f49a741f58722049c0fa43c98a2e4c6a1d9c5170c7a4a3a19fce53067d0e266ec92cb0fb2218a1b8c67708ee27da0a3c45b028d0d960e481fc86b30d640df81a90e3a48221acc5230a5248220c3c347030e2b9219cc3b10b490cbe26584c902b64282177c2ef065e266219bca3b073628f2197d0c705de0e544c542f180be3e32177d1ff218d0bb622a8521086e113a175c31d06e1030627387830f0a1d4437b83d1019203040fe42dd88763bfa16cc40705ab157475e81da85a705bc79b8e8d1ef10b36231908e8593017476842af833214c4279850d11e10a5e34e86210b250a4e1cd925285173cd44fb83268513264c143c5d7160909e626a900e8117014c04542738f5a1cac89a859484df18f46fd426184c236746bc826d19d5098664a8cbf04f6358a12fc25f04c2324c137855f195909be6af8275195d098648f827b04de32ec2af8cb884bf097c6a48d770abe35c212fc25f04c209b46a6855f1b350986652855f19d1097e8ba8d9884bb4c24835833b0242434418d415582aa368a12cc39b0b2509563108e0a83ff09540ff8f1c84ab07fc322927916e9091e3859102845b16241f185be83ff19140ff8b750c8a191c5c186010bfe2e1c12391a9225201842c186410d1e225c44a822d04b209548b88def226e47dc7e384c1255109661f08f4d22e2219c18789590a8e133a116c645136e191c5c18b87048e46a489485830c82225c44a822d0bb62bd41f0825522e108b6322864717062e1c12391a92252160c3208897112a08b412ac2651bde1c3a116c6450c8e2e0c1169170848f19145398b7d0c8a26dc30f85d7047e4612116c6450c8e2e0c1f08af51ce224c42728dca83ff17f40ff422588a2087e1c0843683ff191c5b786470a8a2224446835083cb20b443041e3813e11bc853416382c6078c69281711939078e0b58165192d07666718ce70cda333a062c06f018905461608986829b35041d94145a7060382068d31d06b5032e0999068811f2a8c9b28b5480fb197c31d846480eb11740ec875c80af041c02c80bd0a5e40d476a402788962ca2008c1e51579003e07f8fb4801b089c865824f21fe44a2004c44f1c7e148422a40078022023c67a86df001e34140478cf500fa00246768007191e015c6788167001a032c06380ed05960e2468680750d52009c784408f801233b40038c8f00ae33c40b3800f01da023c6798f070d661dd400682c119ee0b1c67e82c91a1a341415d8cf901962f5417d8d0b1c9e103c3f884831a1215548b19208811f003415d8cf9058233dc00780d504b101f600780d701aa033c3fb805719e200340038c8f14d633f415e8b2f19f1015e007810d002333e400682bd19fa0aec5e9400d801a03240048ced001e03b406b80d5019e001c647801119ea1c1c006801119ea03240048ced001e03b40038c8f19f209c42ee40119a0a24fc6808007191e117422f8d091a1a16f41e4400d801a00445e9404d83920d92008c009000e323c84c8011001a002467688e3009a073c67780570d523a94743891c80af003c0048ced039233c484980ed000e323c02b807c809b013467c800919da001c4968c8e809b004400688e3001233b4007810d19e207240768007191e018c6f64011801e035c06a80cf0fd5003667e801119ea023c0a28cff1a0a1a6c04a8cf7045a025c681800f01a238a4679800d00060024676804d19f2053435486d722a105360038c8f04ee003c076805700f10516047800d0006002467681d5001e03b40038c8f028a33e40868d0519e2100c0b38f1900ed051604780971a06025467b800d001233b40078007191e05148498cf106b23b720a2c00f01da001c6478403028a1ac435987250eea342c13e847f05d610e414a9222828b001c3fe408f801233b40ea800f01da001c64780630eba1aa4682804d011e1fe467c408f801233b40ea8007191e003c07680d1019e1a6c5ea804d19f20314679803f04ee015c362404d801e001c647810d028900460048257063500260078007191e00240868cf10fd22c4c67a8007191e0a4c5898cf502b201347528735001e00240868cf11a0a03b40038c8f00c6004440586ad0fc233f40e58261058e0cbc19c85a71a1a19ac46c40738abe14e2026c00f000e323c004804d16b633d2026c6a9000e323c1498011801e00240868cf11a0a03b40038c8f1a0e10340b9807c8013341c0038c8f050e002468084c71a12341c0038c8f19f22c4c67a800f01da2b143b78d0508ba156c241400999f22c4c67a82bb000e323c13880090d521d447528721048e097400b83d48013001c6478cf9162633d4138800f01da0344067869b17aa002468484c31a0e0fec569807919e60104717870f19fd002615d8007191e09c400784670022073467890931656044417780091f92) (ReplayFast.packedGroup 6 0x6561a2831a82c717c492f407180363f82035c07100d63f0205cc45b07a101ae385807106423764965881f106e058c6ec823f10ae08d42e9806f00da01ac13591a910b20c6c2e886470171058e038883706424b2c6ec881f02c621642e887230c8e1f743f1872b0f6e0c0c3148d5d10c60c4c2d981950b690c4e2f8885c832b37646ae885900de16c41c4833126e9058e6ec917308a6215a0a6c65f162102fe05f807680e31c2c03680712306053440b806d00d6058c8be814d8ba619640a681ef00da01bc1898331259601ac0ca8193024e20dc10688510e0906560388ff8829b01b40358195029a205a385c07100d6106a2e9c06b0e150dd6292903e841f083c4344215842a0dd22e5c5cb0ba62e7c2ec8b068ba7174c2e68b028b9726444e285cb1391188686883148b2f188418286250c5621921a3c587044e16820c3c187068e4e5a0c5c43d0fa500760c5801c82ab0144044401d8b7a183c035810b07ca0b3c044801d02aa03aa2bec57d0b2d1eee04d9256831716f40c581c38cca182a0c5d14f031a062c0e1418396f614cc5c740e380d6014c11381830f76022406780d5217e038c2dd87e906fe49ea071c06b00a6089c0c187bb0112033c06a90bf0f9a16e43f480e31f8e01ac029822703061eec04480cf01aa42fc3e685b904a21fa41d5927a8f9b014c3dd808901aa1f3485f44ff89fe11bc50247fda34e1fda3fcc6390c762d72053c459087a11f476c80a68fef39b493d47bb8f76089c20a8d510c1e1fa486547ef826a12ea24dc635093a126a3f5ceb9092e4a7224dc49b006d1fa602982510b063d6a3ddc2270f761f868f587d792f2183a3ddc053044e01ac54e84130f9a1eec89185b9030637ba3e6c2271c7a09423e5c45f09051eee0298f388f4b05ac7b947939c4a17023c1c09d2441024e0498f528e2b1c547124765a6d225cc3acc23d047e278a3a0c05507951cee24a84ca8e7338e47544737812a0ae475d47138e260efc89147359c2610848ee472f8c721e4a09ec37f027a0f9a393c6371be11c9624684af1ff204d41bf84b68cf719ec4bc93748e47191c2e8864e843f11c410f47219356274426c89928e3b0d747698eca8e271c4c2cf47178e2e175c2ed8a928e2f25d44be4715939e469a389d02b04961692388c3bf1675009601286f68e1701c420d884a8e0f3a9c18b470586ba1cfc3a0872b0fbe40a2381cdff2159154631d863d145d0b1e55385f115510b0e16382c31af5153e19182da827b153c84a4135826a04f401b442d838e154216cc04105b1053e07f814e84ef147c216426b84ee09aa07cc0f91f891bf622f88928bf700c42fd427184e242da36fc461232d13de20784f68943116c25041ff8aaa07fa36ec0ef1f351b2e01d8d9682cb059470346c58a522dc2358c47711411a9e28993168d3f18f480846218c764baa2fdc01f13d116ae28987168b2b148c81245678baa48622b2c05d1ccd154607881fc8a3b0aac02b43ad85323372129c05d006e423412983ad1c9913de01f827b178511fe2808e2c88cb05a476d43f18bfe0f7c71e42dd85ba0fc41fd83f307da334a16ed1b105ba101c1ff8cd885bb37542068cd0846704fc09b868682ff14641cd84d50ec9055e31b84d5091205163f988130f220b7427b41238246051432a8a8b168e227a091c46514f22a34091853314de148c2328a790caa2a2c2ca8a8d024614cc80e8a6e824719540918a8a828b1954545846514f205fc53184d502ae0cc40a285fb0a3905fe0ab83310caa2a2c2328a790bf628d472f914d11f1055e0ab8a8d0d061954545863708ca29e473e867d150a152c32387a114de144476741578caa2a2c2328a790cd616540bf862102ad05fe32a8a8b0b2a119453c84d509c6298c7f788f882af1954545866b0b2a05142328a7922561f943d38567232200a42888a6321e229ba0a2c14514fe195454592e108ca29e40ab8a63028a29fc1198655151605fc1c8839b0b5629520bfc5170d3d055e2fd8a3508ca29e40fb9230828b11fc3c58779046617ec51a846514f207dc47c81ef0caa159472f8a630d622a1435387e70e861b2c3418157148e0514537848923c243f41c88395024e295483489df02fe14c433e833126de25ba0bfc4f7083e05fa0abc6cb1f7e1a0c119846514f217ec51a81f711f2397c531856508fe1de442288490d8a055c2a8854b14de47843098eef072205d64ac841c82af3efc3418e5f0996055c0ba8f250c251b2e119846514f217ec51a81f711f2397c531856508fe1de432a8a8b0b2a3444362c4870c66418a358c46514f217ec51a81f711f2397c531856508fe1de4119865515162d1c894859501c20e441f0921b095511fe119865515161f743538a85168e11fa119c5fb146a119453c81f711f219541198a8a8d4f195454586471cb51a7e93a86528d3709a486589108d2b1a4417e86128c4314cc81e8a6e8bf711942f1ca0702ed177e2fe92168bbb172480745aba45605da087c083015e043a2cac53102472a34322859511f2195454585650246119453c823389aa08ca2b2c46514f2145c11941238b2a23e42328a79151a210c4239039126e18543f282cb06621e9c2b385651d1236549ba873b064e048c2fc45958b2a1a44546846514f20c7c54584e3261624da2cac59514fe195451a846514f207dc0af8a8d1516)) (q (ReplayFast.packedGroup 6 0x2b607e82888023034400885bd015a133a07ec5db01f902b60ec80d1002216f42648631092a4a1c54e82650b721fdc30085ff2276028c38b85a702b20574188830f050e05440758dc91b7636ac6e080ad141a0cd4199809706fa347c3638dc48023034430085ff0bde44ec0ec80a30c962a74178831906360c8c198894b112a227c449851725fe049c404818f229e06ec0088177064a256415842f182b222941918c6f1145085e00d8a2c82530d34350817681fb17544e340d181fa2a7406881591ffe133c00e812906162274103c6c50c1d04a60688d110c622a7407e8159099e00747ff826722760764051820705e204a2103c809031d04a60938fed0252225444f8d751125034689d81d901461c5c325832302a240e44f687e70e8603420a8c895113e2234436889281fb08b40ec80a30c962a742e287930b820f940ac815b02ba162c1918287006e37346e4831508d603f407580ad00522f0430540fd9b16169c06a887b05ae023410d88391b4a367c6aa80fd02a1076645b92790c0217fc2f786b501460a1c0ec81590d1e2a74298854701d6085c2bc850f0c2625640c78127126e2a5444f41d98c0217fc3478a9d0e42081a094ca5b03b2433c09442878786192c1918db505de175c2ed890715aa2b843528a428147192c14380a30c8612343ff81350bfa18341198ff90b6e1ac432191628467190c246860d064608ca306c5bd0b7213340ae91631d7d08ce54e8315241217a41199136826b2a7411688f902b23fe41f2890104ce099400e8725026a063c385860c920305642468a9d26ea17040f6858b0e4a147c5a3914491f3123419188e3038613342dd86430c69070e132822d091a2a740ad81c3006d238e90085c48fff0a1c051848d0c86132c264815b0a9a11342db9136889b123454e85c10d0e070e0e18fdc8147192c47190030bae028a143c8b7050e0e162928384850f1ad43478637153a238c14383a9089a23e429885430a8e49e42f78601233e03ac3ff8217120123e622681590d1e2a747ff92790e421804103444d91c60ea435a82870d1e192c31b8a9d064649e42f788f90a62467c3ff844d120315e428787a891f318042ff8a9d0e4203ac0ae84cf0b7a0c62390c68f2406184a143c8e30c960a1c390420781d614a410348e38bb6175426c89a2916f1a3c269ca9d09a61134293460d8cca1832352c51b0d4922c629884c71add229631984c50b85228e7e784c8914317fc1ef85c4913f292c2ea8a82912b2e442ea8afe91272ba42ea8b5e911b250c2ea890e91130e9401b47fd82b61ff243fc159153a3ae41f086332536170c2a3854304ce03ac041886690f70b4418a487984ca170a436c51726a921a609b803690cb196c32e8ba490c70f847fc4861914e224491580611941217624b84bc90b305847f84857872221ca293c68f0a4e15e2428c0bb0a5e06fa425c5332315212610681bc908f146c29a406d80da46da422c1e70651055e3418e3102ad210e3418e30906f17445804831906220dc21e843b1a2d20de6d884411a3520c668e8dbf087e36ca3c1c961048225422dad069222e229a0ffce090245061e7df818682af1a040ab8ae115ce16d451e41a78c7e46620abc68103fe055c05881a680d701ac3c147bb80d61eea3fec06b0ff9126e035849a8fef01ac3fb47ef80d61fba3f5c06b0fd51c9603587248acb01ac2b2413580d604d2389c06b0e251c460358710846701ac119444d80d61132129c06b04a5078e03581e28d0f01ac34344bd80d612f2197c06b065d0cfe035833e830f01ac0c3470f80d61c3a416c06b1c511bfe03586fe904f01ac815482180d621ea40fc06b1c99205e0358ae4869301ac1a4481380d62b8a405c06b12f5202603588788fd301ac508433d80d60cf23e6c06b11491ede035904e8f3301ac891476980d644b239ac06b1e511c2e03590a88e0b01ac84246c580d642aa350c06b1e49195e0358ff28bbb01ac80c453f80d61b12249c06b1f2d0d460358e5281d701ac075403780d600da112c06b0925069e0d3845706de0ea457e851715b21fcc3b4938315e6122439a8b0a834f1c2c05884d5270e44f41a8415782ae02c41b7881327062bca0abc1ff02ae02c60358d0f1f7e4e0c2978a9d072603ac05882251c2d055e22b81a702ae4e0c1d4869d0fbe4bf44518531069e410c73e819900fa2bba0abcaf715aa4e0c57683a902ae14c44514351968e2be20ffc68103fe14a435041ff8e0a14a488a865706a21ad40ff890d12024ba448441ff8a7e1c140ff8a4915e604b424485dc8caf0d4432b84448bbb115c1d4836f10c907fe26e85dd0a2614fc51f81ff0cae04b48d1824113d50d4603583508bbb13741d486a5148a191c2ee4705960614a43cc87050d4a290a3ccc51303e22bb229fc5130a362b421a8c53f06a1164e28d839b02fe186c30e8ab90b2516262c492448e47135434f470ba49a2bda382c6a1120d195e3418e150176224400d92ef1c3d174e32b89068b6b114c4c245b38bae17244c645b189aa48d21d4c65d0cb60ea4586436f95ce0dbc58143a9a706197c32e8af0871302c488943798a96132a1b3c65f1c210d161d492de86430d9c5e2431380d602ec45382f505f614bc83481c10f761e64448426b84ca17020a8c1cd02a101be1bc839e80db14c4459406b80d601bc036833b0635) (q (ReplayFast.packedGroup 6 0xd1e3208a9d02b6209c31a8287898a106a13dc2190012343c34180110c261a6c1a7937481fb3d8c1d8858501f9086602b80110c822a742c183e11bde45c4132819f8f3244a202bc1c300120044320864b153a1a0c02b848d0266067c1e091370b0e209c1a1815b0329067e00881c300ae04cc24680090d06190432585a51c5e0d0c0ca815b033d06560ca854e833f00443208057091a169442a8a9d0187159425d405780122a740cf81c300121a0c02b813d0ab23efc1c98a9d1a1e03ac076801114620a1c897884114d2392426482ed109e00e402f805504320f240968d39193234d4693827b07fa030a176c0110c822a743874287838628c4004868300ae0e442ac8fbf07262a7468780eb002219041d586130c16041c14382350b3a458c31a9287090e11442878780850f16841af8633152d015e0048a9d00ae067e78e85450a7d015e00881c300123efc32086830726343c2d2859f0b0a015c53483e70b0e18cc2ac8a9d146213242a5821907aa0f2454b83ef025a15940cf8d751a722bac2108afa84331a0c1a19375042b19dc305405782f2184c02b82ec83872d1c004413390aa1212056c5291ff5003601a8033004604ca004c01100120a1c54e800d0e2602b4347849902b6132c2a18ac0801b0044004828724f21a3c7778f4d001a0bfc1a388d8801b00440048287001a070c3478eef01ce0fc418e821483871a3c560400d9e9a46a4006911e833f260c2e88ad682672a743cc88270b3d00263258011050e02b40048a9d02660c8c144815b0e2605da099c287015a00241f8869115810026008828700122a740ac813302ed031606282190a2e14642e8899482671c4c01985fb093204cc0cf40c5818a070c28d85d116590fc606b83dd101d0d0e134897909f908ce54e85a512221e62101c58704d20c52062cb510ba22682056c0ad00220a1c89491a90c96031489483b907e246a434a82330686080c7228ef120d50d1e89483b9235209341a3911e815b02b414340fd889e0bb4514883e801303f41d8841d082a3d4400440fd9ec618cc1d88339252a190420e841501c603f47e880090556183c23a89f6890b123468889cf13fd11ae2b5802888d3215454e859f0c66161c3f7444d953a16942d083c1104d0f560458ab50b490f261e485d10bb624221e4c8c30b9e233a1dbc3ab0b3d0d7e54e834d8b4a0eac3db428986320a2418b433f8c96038219ac5850e290cce1678fa285130d1c4fc42878c96038400840c58b06190454e8acf1bde0314452876284fb108498942198a2e146458b4129874a1f32008c12909da00440d081291fc21bc4068801b145504a6094834f0d064b9c9cb8477108a05dc0bcca9d069904a60088129066a068414483b706660a1c10c83d503ee1f943f386e50f4e1d0c403833f0ba22ddc826877d0662049c1af827d02f10cfe00883b7050e04a419a8333034208640fb828907aa1f943d38807067e26ba1dbc011051204a419a81a10b92175c9c788cf12fe07dc1ea87e50f4e201c4d8833fa09a0cc41b48614825300441338a9d067e0d3c34192e7272e343c23b884502510cfe00883b70792174414382890c96056472f833f1d86185419883df8b524dd21e4c011076e25ac14382890c8a196c72f83c913450ede00882890c8a196c2e485d7271e25b41e48e5f13490d363508612867f14c4299873b135e17445bb4335866a17242eb938f09c6233a19ac33309c60a1a10ccabf0ba225f20d0c33b26122a742f19279116606841098477067d085610c82150aee11dc93c42f184260dd2144c28905e10a1e14389b8866723342e8893c86170d4493242f1938e17445d042898b92175c4e542878ba22e2a0d1c4950345099e2b385b30ace20dc4c542158d222a741a8821501d5004600885570bc60042119c691153a0d4441180ea8387145c28d899682a3034c06b85528147124c3074011814600443258150830b0edc20e80510975054654e83e110c6123419184cd264605740a885ff0c0203ac43381090bfa0dd41194151891a4c8c1f084cd0386238a094c177021f202407586a1021d028e00880ad014503f618a8185063502b654e808187c2056443f929b1d72469c24a81d91366170c75f826503c21fac04081391131028e00880a30bfe0f7c45081510b7d028e00883e1051202b405182870b7e099c3258a9d06460c5c9048495025203f2133c267153a057426180eb01fa042c4334287953a0a242dc860f00220a1c051864b064604a418b42898022192c1f085c30ec60a1e1f08a9d02b64a0434341518b7616e420d92811c82183a09ac34b069a03aa056c0ad002103f624280d18cc6184a056c3e1153a4c8c26788030c62229413292810fed028e0088a9d07c2106c20a8b59250222dc3a08f4110b90046008848d0c860344242801101a217bc05185fd015a24dc298864b1fde0c8c4a5833106290346008864b24f2034409a8fee81a3192c191801124f204d400880d1091a190c2a684c881a30c640ad844c8023004429880a301a217bc2fe89370159034600881d901fa05640a880d083b318cc26085be82a313342dd86f10c6903f60688265045a004429880a30e2e192c19182871b9a2d1c056861506620cd41998317153a056c26380371b7611a40348439016e347c6e2809101ea0fd436040d18022028c2e288b1168e) (ReplayFast.packedGroup 6 0x2476587dd0f5a08fc139859b032f049c1c88818831f05fc05681970c9a002476587dd0cb618dc0c783948c9b0bc40bf418f8012063a0cbc0091d961f7c32d863713aa0bc487b89da82ff02b4004829f02fe2004326867482ff05fc0048675031f3b2c3ee87ad1ffa048a0bfc0091d961f743d6864513aa275c2ab817e815b0a7c3878a83138e288c59b823b015a063c5c887290d3e138c0cb8942831f1c3c14f8b3714462a0c4e3823b08da02b6541800916be146c0c7831d188202b43918b90831f2d7c4a1818f0d611c3e2708009053e14d417281c28de326ac4e0848513391b1e50f89fd090a282a0bfc17f073615f42cd46758cb63b2c3ee87ad0d8e1bc4400896512c619d409146f192a6253c4aa86e58a362b2a363c999108e268a326c4530a6a275c28d89d4872b1b1c4b44361835216542989041236d0cfe21187f084db314462e826d17a1015e28d84d9072a015a14fd1a9067e28041b0864b0b4218cc87787130c8206944cf829e867f0cfc1b0864b0dca0c8c31042db82b60b6a053c0f5014d0a7e0ad8323053d18861a78621204d015e31b80570fba193430c8adc80af1de402b46e5869e0f7a2a2c6330a8a12ea14fc63305b5065e18e813b04160a7c46e8196853f14b414f46b1825a1ac2363cd7312c51b0672f936111e51af628c85348b4714b42d185451acd1ad632e84368d6343cc91f864c80af015c3d445d589aa1752145c28b0d42183a352d0d1163d0e261c48ae909ba243a34dd2f306c60c9a33ec9570a2e255233dc665071d19de781841a8ce300b4017858c8bf72cd45bd842117450d9e244836686df17ec1b746278c723d82311c39b0f71044601f81108bcb15ec817452b8c3617921d7c3af0a5518565858ad908422bca306c919124e121449d449b8a364cba01acb6716c617c45b54023804600d404f849b0865180632d8ab28bf717ec5ae839507322cd22fdc39707322c6a286c50d26921c7a2f2c63910ed178e3968fa10bc9175626e893a87170e2c26645c7898a0c62202c6870b8d10063e88f7d0baa100420884050816334a2edcdef10ba00da2eac4010baa101c1ff8ce08bab335c2068ddc8b9706448b244018b961754200840319c9175666f84091bf10fde1fb8cb682d7362c0b58d3e8b9f371c6dc84411a410fde6c283f71b11172e6f08ddb081e3352152c2a5125117164cd8421136917062919012818b03145918511165915ce3d687c12262398c396450b891e15cc1c0850a8b7b055c52540df88ba037a14bc64f0fba1f7c3d6829686f312541bc45bb8c4e12c22dcc52303520e3a282c029092a14122d9d14f196d13f62bf90a309fa440a2a7c52f0a9e030a2d4cfbf0726343c293824b04921904558880a8a4f43bc3508f1501d50c2e18592bb0a262db2106c20d0a4d164e07d80768af3275c28b89da8a9f3d8c19c858724aa153c1264573891e27946e945678bd22e3409383910d79156647784d511e5153e29792a7018515363ee87ad10ae44c22a3ce2d0051151609f8137104d150e91587e9112114fe0ab8ae889fb08d41c883b089570a3c8b543358b060cd2242c4d50b25099e13385ca88d304043e543ad81de0eb212ac61904a901ce22e807287ab03fc1ea414781ee051a135c58b04d500ce01985fa889f055c58243b78b0a0eda226c6370ff110be32e9016852f18e414b43fd88b210ba1c6c033071909e628b8278855f107c15740df81f6037a1f8c2cf0d350fbe32e8e26801f07340074073839a01ca1eac45b1d31006604b801887930cac71143c18a3638ca1d8ce930f1a336a1d5cfe90c3a39ba1c4c4d909ca249a1afcb5f0a2e2e421a3ca170a2e280a185d2bb169d0bb628f892a85130ed42d2427b834a00da119c6a1054a15ca10ac4211b25080e3418d61102e4e5a0e1c805162a14545a24195956e145c552418f96be13744a1417596ca13744a3413d96ca13545cb4133a682298207ec05d006d031628a851916dd030e8ce80e08117191433840578c4612aa008c21302ed0026008800900ae1234320864b153a022c71780c30c820f042ce87f68187192c008800900ae022c34180c30c2610742348f428187004432080090c96015c0458855091a38bc89c8a9d026606540ad80c2811744e424686410b4a168422683b50b0e056c099819480af070c045805700120044320864b153a1a0c1c98fbf1a1e03ac30981790d2a0b8472c810b020e1a6c07e813d02ea0ee42ce834722c60c6c14487a106460cc4632818f018a2b7c0938a2f206628ca0bac0090116343c3418a9d0726184c7df8174827b1a0c30585a1046618cc0ad831b0cee132a045c0090022190454e83931f7e343c075813d0116167403091631f8e4a141c4408b8022002404581c31f7e167c319858507ce1a0c10a84c8827b022c00481c30d06004402b85a50b42161c1a1813d02b20c3455a8c9b111d04f634185a10b4a04f48d3408b8012070c34180110c823ec433e8a310406022c2ce8def05da089c71784c30635022e00486831f7e004402b859f0b0a161c33d83e701160fbc9198960840700240e186831a1e3efc1c980110c9616842c382030cf60c8c0048d0f153a03ac341830a843314b449541958a9e06544bc921680af086402b80090022192c54e868307263efc68780eb0d2a184c085841d07720d1c144827b0645))))) (q (q (q (ReplayFast.packedGroup 6 0x153c05d8b9f00222d8c1338511170206a42478277065a0a3c1de426781760ebc2bf854f04ce1af2008c07102ee0a4c543801100e22eb432d8b950a2e2b1c2cb83b306620f7c4a242a380e22ea41498bad1c622d8c151817700360342151c071172a18ec70a8d2f167243745c0429380e22e5445a8683150e38c45b18293173e19046978b810cbe05dc1d985a912890a4e1c98071172a1a0c7188b630a2e2a1c31e88b5175205dc32e83b30faa25143d8829300360a8c37f80d7021e149c5838235248d0a4e0388ba9172a1a0c7188b630a2e2a1c31e865d0d3a1dec3ea87671c2a34bc59c91fd1702110c8f084890ab6384a038ca870a5222d4038833120a22e0419383030a2a144c59c8b6305260a3c22243038d1e0c0c5d6807120a22e0432f863d0a52198439983750c561224182908716c50dd632f863d0fda1e24198832903320c9c27c866d06ea404c5cf437585060fbc5d44303a21e01c61818b810a9614a40088ac700e241545128b9f04820dd432e8ba886eb18f47ab866103de1ccc90e917a8607152c0088ac70c7a197c45b9225173e3d5c330869d03de1ccc3d780710eee0c0c314859906ea47f22cbc63d1eae09bc33081ef05c21ccc8349193114d152e45b8b390a2a17cc5c043738e260382183cb390a662a1c31e8ba91c26187442542a18c76165a038c0711e99097614682b0846314b42a280c283eb15c40fa887283630c1c97c87310b321dfc2dd4011a0d60a0c984833b0d2227248689299063a2a1c0d880111c8a0dcc51282e10d360a841188719226e39545b188ab06110046008833b1cf641ac868929906da4c2412e89c90d2238c45b188ab0a9642347b688a88a9706bc15a41b18d2208ec11f8a25173e39140d89012847b166c899823c8a3b00f4108450d8a023942092c6330249141e283895c844b04fc11245078a0e3f6435189e085d30ba44a64507938a3f6451045038c9614746a7449d8cc21f1c21b43958be20e52238c0090a6910d60049248873b0ca48f7802885d74a8c21a92a305d62fac30742eb8c820e7424e82eb08e2152c8f792a3013e21341248a29086109261258249006d12762d0914925464c442c382eb0a0611c42a591ef01c216941dc886e85d70bac95186330ad619ec28642eb85d618242e042eba546167c04f860b0862199434880e901ae11bc17585071116127438882fe88e31a3c305914908e24b1c2cf454ba4d2152c7664419a57a1062378c069012e118475d46ed82363d542b244bd95ee07dc54944ab94063b5c52f4265955e099425544b5896a473a0ffc57503fd12d609b813f0c86412c25a8a9d097908f611e87828d8f002432284368d83458430546bd8c721cbc8d087d5072208d43e283b08d6306a4196427d8a2a09f234fc63b26891a4e31e91c089c71a4c27184dd13411a4e46384d5119519d62618e2e8c9b116421d87f480331bb400c44678dae1d442338c9f23a1189642f88e48c430a3c98a44b389661e622a2c3b50a8a167a065c3b701960d322d1c6570569135e32086330b0a0b6a1a6c3bf006e092c1a642db85b600da259c15b15121c1c134444795ce146c56c43bb8776168a1e9c63d0fe61dfc1e984d7088e12ca129c6410512123481d8a191c5e094a30cc59f0b4201843fb460d889e14cc57642138912084a2fac23f139117b64e885cd175917ae31c8d728bcb2d1c31042f98a4606a419682f91e8d175e4df8517135108f611f823d13a517562b489a10a2626b22b4c5110ad116c611f91a08b37048c11f81230482256a2c4c8c50736231a28fc51f117a08fc46b457ba5422922094c185025115be5ca851916710e661cc8a4c877b40b43e6429385260ef43e6455994f6145c532452b9556145c55d4525973a14645a0451f84824a9228ec6c109c64d6a285c64b1a9e3ae4099406fa08a01ba270c497006d04a6094881e816f14bc05b926287fb02ec297906907fa06fa258c1a50659124695592b514b912162ea937887fb047444243d78ab213742718a5c80db093c03642f9883e17d20c7c2f9031d0e5683287030f550d8643985e5226d0d161cd84b0852f0e6c31b82970c361864873434194fa299c2428a5885e31c9c30c86251cd10bae28f850a852712441a2427d8cba09f2139c0ff07ad09561bd83fc8427146c149417f8ade1472036c60500d902b6292834080db0024270855700da05fc05686f1047e084c5998b1d167e13547044213847e084c2bf91030bda1eac3df82e520d60cec1418e7b0bd6183427188e084272e6c2428b68815b01b42ab88db053e21945c885b116bd01b6056817f00da1a4476587dd0cb60d842708561159505fe0bf829f150625cc52c85d70aae29f424284e114cd063e88d85ef1ad905fe00480ad02fe3b2c3f1869105f2048c7638d6c82ff002414f8a53053e05fc35e8a7482ff0a7c52982f1053e211c52f406d84263914198806c815b02b40bf818f001235fc229895e831f02b40bf800912e629643ac818f14fa146412a852b086d063e0bf80ad08da0024139818f1afe27f20c7c2730012063c6bf86c6831f09cc9b480090d2635fc0048a0b0736166c3d9877f0676063c17584dd11cd09ce0048a6714b212142ab8a7c831f146c1cd891b0b1105fe05680090c8a05fc0c7880104e6254c79f857b226d09ce1788009100209cc35e895684e7) (ReplayFast.packedGroup 6 0x1f4a011cd890abe352c0868d7d01a6035406b86571a26042465b83470046226c0c5402381aa003e14a829d0532356c8048d7a800736246c6845d068e000c6c2800f1a2601cc6a58109021a32dc6be803b0046361c21e8075014e0b8c7b74023821232dc01d810d1afa008c6c4845d068e03b403f847d1ede1db444386b70fa60a5414c826680ff362406b843908824b1c6c14073812201a46c4834704e6008c6c4845d068e01cc65b810b1afa0ae46bd807f0ede1db43aa86b7012637946c340939b1203b406a80931986356c80482950151024e21c844117d60e046c14073839a362422e834701da035c039876f0f2e11f421c843d0882361c6c181dd22b501ce01d83470d5a068a011cd91004635f40868d4b00d20d1c6c480930fe21dbc3b580b30f2a17dc03940b3868e1d5456d40939a9602446c4834704e5008e04880691b1211741a380ed01ae315c17082bf08d209cc3b7876d0ed6352c35686b70eba024c084807903ae350c65b80751a7e00ec6c38121014a10e42208d83198a38bc416400f800636146c6800f1b1a361c1be81051a9607340838d7d00d2362422e834701da008c6bd91e50e6d008e6c381070206362406a802300f20aa48044079996e221c0888d5a80470df46c4845d068e4622007c1071afa362422e834701da003c35486b30ea21dd4011847d08d20ddc21c8beb1b21003e6c4845d068e03b4007848280470d1c6c4845d07a1003e0828d4b00d2362422e83470ede1dac3aa80232422003a011c1071afa035c62b82bf1b2201e42189149004501e60838d7d057235ec15f8d91020632dc0598d88800736246c6845d000601e46c38387018e344c0818107196e35f415f82b900fe36446bd876f17d61ab4059c0b30896402c6c18887045d031e6c68d8908ba031c35f877500fd031e6c6800300f2361c1c380cf018e32dc08581091afa352c15f82b91b2235ec5f584391c7e330c8e985211ab634ac08f822901f9031e03c8d871b1211740668d7d021a031a066c387068e0afc03f8d910ede2fac35684390d960b8c3e940c780f2361c0638d8908ba0d1c07680cd0d521acc3ca8775048903366a5803b068e068a03ccd8908ba0d1c03c876f0eda1ab435b80cd1afa041c086810b1a26352c65b803b0347076c6c540cd868e362462b82bd057e0ae46c08d911af60334689843d1986356c1148a1b1b0601840f28cb7021209c40d18d4a84e3035c067837f082600dc1f385b71101079613886ca819b35ec6c48103196e363c27b8d5b0552390a03cc3471b1203b423e843d1a26041c5d98d7c800736246c6845d00f2344c081810500fe32dc6a58d89068e03b410780630ede1dac356800f000601da03fc3471b1203b424140799b12363422e834701da024403c8d3f00ca075c06640799b12363422e834701da035c06a80cf00fe352c084879b196e35f401d81e507f201e20f2c1e5196d01d665b803b00c635f40488d8908ba0d1c076843d014e11f414c876b1af6024c03a8d43064a360203fcd8d039a02446c4845d068e03b403f80cd8eba03343b584eb08fa10e421e830680ff07bc1a380cf18ae018c65b810b069a104c03f8577104a359438d83db098a38bc16d434d8aee214a1a3cd891b160c2e2058d8e860f38646c343059b123614181c3f51b1d0bce2048d8e854710446c74293898e361213bcbdd19860a5414c8d5b04cf402c6bd420f82e6362a0ffc3251af507961388d7c8347474c6954195981a19a208ec39119b502de32583eb032a0792038c071011f0a540bb407183fe083c04780b70346047403883030615083e0d4850f0346047405b8851041e099c13b82f3051a449213bc1e31121099e2878e72823b07fc08e80b70a1e19f42bc845326e60d1a0ffc0b70a1e1a320d1c0b705ca158205bd36d02ee0a4c05b8a9b0ac24e0c82688db06620da48db419587d6481c1aa40b7a6da02dc0bb852b04ce065205bc0b726da05dc0ca80bb01960a4c287910b04ee07fc11a88a703460c0a13bc2770922114c2b442778196442c05d850f04ee08d445381a388a210ac0d186a084ef15d49a182a307ad02de9b68177032a09dc9b68177032a0a4c05b43038922114c2ea40b786060a3c18291992086006c0d280b7114d0c1618180bb0a1e0c1411a88a705f61144014839d091611bc38243058aea07fc53e8a5d0946048a181ce93065a08d40d4857509210a8e24a81590a1506560658293032a0a8c065830b03524e0c826885106be0cc40f7871c8527002454d80cb05260a8e5ae8517171d0a4e00482778a56099e2ac8a9b011e06a442d904d10a2049c19881ef06ba1cfc3958309047e175a125cd0f01d5082e00491b6823b282428b8a1c816f02dc2a140cb8a5e40542a740719dd214bc1df83b7069a01c4065801f07761694809881306d60ff2065c3b7069a032c834811d10a1032e1db824b077e14bc3208de3102501c610580ca80230a8c332807102ee2ea41498bad0cb62e5445a8011167215bc1338b630c761fb43c48277173e030c389803324fa2e0213bcba900222ce41338b63078217d454342679752004459c80710ade0a4c5d6865b116a08c45cf86390fda1e24133924105062ea459c826705262eb413b86b1170109de0388b95060e49bc8234267883e10848788b80802301c40bb8ba905262eb432d8b95116a)) (q (ReplayFast.packedGroup 6 0x361404281cf01a500160028d8d03c200946c18d8900fe008c001841308e632dc54e80fb01d60adc06a40859b16362403f83e90046000403786a9010a164c65b40859e0600fe0128d831b16362403f83e90046000c6a5803f082602146c28d3f08b60724037876b029d01be3a886d703360f4201fccb71b12352c0028d8d004a360c6c5807f07d2008c03a8d130366350c0e38f370dee1b6c01f806e80eb03fc011803b0dba1aac35786b70df20294848842d087201d201fccb7000a36346c58d89004606cc6a181c71e6e1be42638d3d1b0900166c58d8900fe000c0028d3f010a32dc054803f1a9502a602380051a7e046c0128d8300be02460bd8140807f0fa419f855c800b36246c5807f07d2008c0eb803f196e024436b80a91d6e352c00282d4807f050c29880251b0600fc03f409187d20242054c02301ad024607d845d0ab63c8a01fc413099d00966c58d8900fe0fa400180251b1a02446a5803f1a7e021416c8cb6807f03fc22e855b007e350c08b8464807f06cc01f8d128123034c0128d8d1b1636240488d3f08ba156c01181d31d5203343708d850f3e14dc27584f31c7e361a048c003010a02a465b4025804a352c781800300fe0e440128d4b019e34fc6c48023196e024481040d78dae035a012c39100fe000c0128d3f019f02143e44025839236246c580231e6e1bd435b8a1b1a2606cc0128d42819b1ce425040a9804606dc7d78d1280ff011c32c807f1b1502460d686a91ebe350a03fce7106a9014679b8d88808f008c6c48d8b01520144023813b1209011e6c4807f196e362c05480471a7e014401185631a9606b46a18ea91c6e1abc066407f8152000c0aa407988ea183a028c00307fe10346c18cb700be0222023cd8b1b120c2c6c58d89008e3614054849f0046131c6c6855b120a139c0bd878504c6352a023c0a91b16362424f802318ae0f3c1f9848d01be046c06785631a9638ec0db817b196e344c023803b00fe360c0488d8700a201e206fc48d079e133206bcea901a5035659080d3835a350a067cd8b1b120fcc054849f00462414273817d0f0e34f465b406f9d5234fa023c4a1008e110403740a9827619647ca904b076a363c6c58d89004602a420d8867019e4af46c3843d1a2606dc6a58563126624d42e48938815302a482540cf9226245c2e48914819b1b74064c1b71a25024e5908d3e80ff0fec1be846123121b72011cd890046057c7a880230126352c03f81b71a5501fe03f8cb68153000c0f440238046024c6a5815f18ae01461908314804701446c18d1302be000c0f48cb70076362c2068d8f115e19640048023132102461c6837f1b0e3fac6c24079813e361462b84c90aca01e421c8e8e804732dc6c5841b01be008c6c6408d81ea22b4052405182be000c02883e90806023465b40519a26024c6a5815f18ae01440488321065502460498d4b018e110407a88ad143501460288cb71afa344c04884410d721dbc3e98cc30dfa0a5414c8d5b04ce3642028cd130152014c0288d5b1a56363c2c88441008e03243a583a3094e362a064c6b9143502a60af80a8818f117c22e8d9106923632049c15f0006083c65b80931a7e05847808d2a8153000c75140a788820f8a049c20f196e000c6c5816f010a34aa03fc1711b1501ce2ad8d8a807f11044ee8a1a8047131c0b5400f83b61abc37c8f2a80073624001800f1a26008c6c1803f18ae117c22d84591b2236146c384c10896452a01fc00f1a26362c0498cb7020a352c0b98d890ac608440118d83001e344c0828d4b012632dc0018d89019e315c002803d007e34ac6ad80731b0a051c69f84c30dd901ce0078d13020a352c0838093196e362c001834701da131c69f88af03921e92011cd8b012632dc0078d13020a352c0b980032402008a007c093196e362c0018d89014e360c007816b23ce0a4a007c07f019e035c00180d500e6352c3858d7d012632dc1a3800e814f01fc06780d7000603540398d4b0e1635f40498cb7068e029c007c00f17b9029e03f80cf01ae000c06a80731a961c2c0498cb71b16362462b816b02e234ac08d84c709863d542b280791b0901fe0018d89087201fa039c093196e00ec6c58003068e36242b181db02e61aac35786b70df210b46a180a91b06029c21c843d00e502a60498cb71b1600ec1a381db0d561adc50d8d888127040c6898d890152360c22080931b0a362c0848d4b0ac6000c1a380ed14361aec35f86f90eea11f40648f3702d202ce2638d3e8153024c6c2810b0006315c1bf8413139e13047e7860e8127040c6898d8b000636240498d83015210e421e8e8f1b0d02a66c4845b0212352c6c5834707aa1dbc3b687550d6e3dec0818d13014f03b405240938212352c0818d131b12110429d83d480f335f46ad80791dc6330a048c6ad03c901fe21e8d8708823a3c6c140759a8601ce7cf8d868047040c65b8d85068e03b402080770d5236243a884a08007362406b80d301aa363422e80030abe352c0848657021a32dc6898d7d00460d1c6c480ed21120792011c0030046361406980d501ae36246c6855f1a96195c6898439087a4af46c3402381a6035406b8d891b1a157c6a586571a26008c6c3807f01a6035406b8d890abe352c32b8d13021a35f400780d301aa035c6c4855f1a96195c6898109196e11741a380ed115a) (ReplayFast.packedGroup 6 0x127c29681bd009e34fc42c803d0b65013e09087cd04921882020c00b1b12157c07f80271b0e118c0e680230902108c0fe403f9b12361418180271b0e0df43aa80b91b11004e00780151a26002c6c4855f004e361c01180850b65003e0058d890abe03fc0138d8708c6001469583e9001e360c025837b087611f43b7874b1bae362a007c0131b0a0fa40058d890abe07340028d2b0826362c0078cb680270fa40058d89039a009c6c3802306fa362c05c87570df23cda007c03d001d002e0138d87001611646c4400b9b1636340f7800b054632dc6c4801500fe344a005c00b1b2201546c081cb1b1636340138d87012e00146958003002632dc01e80f703b6010435782c30df201ac04885631b11004e0028d2b1b1a002c6c8800300aa3604027806300a20b0c03581e71a8604540f58d3f0396362c0f780231b1200542b182d31a2600fc6c180131b09018e6c680691b0a0194059405180aa36046c581cb004e361c04b875d0de6008c028400b80160054689404180c60102005cd8b1b1a07bc00582a3196e01fc6c4400b80aa360416581cb1b16009c6c38097000a34ac0058cb700c600f407b80419d06076a005c00b1b0601546c082cb1b1636340f78005002636140348d890396009c6c3809700463a72009c413098e172a005c0551b020b2c0e58d8b004e361c04b80051a56008c2538041196e004c005808d1a26021c05380c188763622053c0271b0e0dec0028d2b0096008c1cf874d0da604c2046c43f1f09004e0138d87012e362c02a8d8103960b2c0208cb7000a34ac00980871a2603c421f90490d85021e1f4914e8027362c02a8d810026013e07f8d888027009c6c3809703960b2c0208cb706f6001469584a70096008c75d86c31fea1b443a587010de60e7c21c843f1a26013c46e829503f63de46be8013215e07146bd404180c6101c07b8e83008101566c580051a56008c6c4856300aa147465b40559b1636240018d8d002a344c04c84931b2207bc03f80ff0ac601546c280271b0e0df46c790770eaa1dbc0a74055800602642498d9103da009c6c3847300aa03ac38282b705a235ec6be84690ee609543ce8d830bf20dfc2098f8e80ff362c00283e907e6459403f8d8480ab009c0018ccb03da1c14890404781ca362465b80fb00c6000c0238d8103aa27640638735106a35ea023c2df040d009e00280151a2602340278027008e360c225841300a9011e04680471a86021c6c681d3000a34ac08a80151a26362c0118f790d9a1b5c0b28d3f1b120b4c0534027810e36346c58d85000a34ac0238d43022a005468980230192009c6c1408d810e01bc6c64087802a344c04380bb0119029e7a78d4a811b00146958d8b002a344c043844b1b06129c0258d8907fe10e40238d43022a008c7bc86d50e9e0e8c2c7824f000a005468980870896360c69580471a86045421c8d890046362c7bc804b07fe129c36a874f0746356c2c88d8e810f021c6c184ff08de011c00a8d1318ae02346a581b908660e3c31a408d800a34ac6c580471a8604540118f790da20332043c015004e344a023c0151a26011c6c681af1a961404237915d1b0636246c58087087211fc1ff80051a56129c0258377070e0e7c6c2874b0ede0f52043c0151a26362c6c480471b1a06bc6a585630a0211bc8ae8d8307fe001469584a7004639448a9837701823612023cd89002a344c6c580230ab606bc6a581cd01fe07f437d8775010e360c02387f0810f03fc2ad8023039a07f437d877507fe1fc203ac003138501be65b8d8b1b1200146958023040901561c091d71c3100566c480f5000a34ac02180231b1601546c183ff094e286c05386b9002a420a02acd8b1b120014695804300aa361c21e84590616023202ac0cf06fe362c6c480051a56010c011804700de36342ad845d011a084421c8cb71c32015420991d680df033c0238d8b1b120014001806f1a96158c03a8cb700aa104c043807f898e0642037c0cf008e0dfc001807f013e0014695804300461b7401284391c321434275806f1a85033e6c58d8901ea001469580431b0a0fcc22d808d087210f46c3838101aa352c2b58d891b0a116c6c583f30046000c6c6855b0422120c65b876b08ce033c69f40d588b60014695804307e6023421e8d87087203d40118563029e1dc437c81fd085a07346a1850d1b19009e00291cf0006016c22583810796027c86480d5004e213412488270b4103562258e8e81a706bc689404787d2000c641804680df001469581150d521aac37386b7033a000c0e981d11b1a360423787690d8a01ba067c18103d103360028d2b0dd63cba064ce011cba3de2054c439087a0f1402d8d128123008c0f581e11a7e0d946a54085a0423c2c32640418082076a002cc571fc2001203fc9c3196d01d607780230dba01d43578cb11b1901be6bd83ad1af9011e6c48cb7081a362a01fc1c906ca01bc37940258dba03bc7d64005808e36246c580251b06017c01f85631a96024454e8d3f1b16001403f8d89007e158c33b8d4a800b01fc6c480251b0600fc6c585631a9600141f4802308be116c23c80c71b2236146be84131b1e32dc07c86ab0d6e09dc064403f804a360c6c4807f008e00fc0548d3f010a116c22c8d851b0e104c04f8d8f018e22bc32c8009137d02a602f809182360242042c03f000a))) (q (q (ReplayFast.packedGroup 6 0x2332000c00b223e000c00286550c820fa45448001153a00940098009001a00442d68027005625c400b8d151922346474380151d4a00dc354803900ba01ec81d8007025a26a2015c0130016000432a911f001200442d68a9d000a000c320827519920054259841c804f002c5448003153a00341248e430629005e005800500260024000858f07d2005c6608e870e121ef42f04017802600242c783e9121500562e38e2e802700940058001000a0fa46668015002e34840098da0804b00140058003153a2a243208059104e1c441268e2f050e0c6200bc015000a3334005911f00062a74000858f07d208a477984b31a4236e401d86cb054a37a435486ab1b52370c75287490576096c00b83a10872106200ac00b0006001445782a5002a05640058005115e333488f8003153a00040338a890c820fa46d0809505821c4c18a825305a20c84846817f1aae34cc6e38d21214a05b413980251b9e173c33a84b2802b002c18c40139ee21b2a005ca9d0c82002c2c18003044e37bc0cf400b8006089c3f04003802616842c391a9000a000c3eb87b48007000c01380130caa0a7c8d480110b4218cc00286410666002c06d80dd1172181c2f88260801746a42d086330c820ccc32a829f0022000c32480050b4a0ee401380150026161c144882702b60c6c00589f70d8a098401a85f10c762e6401581ed04bd00ae19886a1153206ac4258b8480171684319815b0291000e2d283b90b420ce414f8655004e22ec4138b41175e46a400885870c66056c00180e907ba09a42688e8f08ee152400540038b4a46a42d083b906720a7c32a80271176209c2c384d705122dac00283a7002a01c41c88ac10d22056c3198a8f06460a846888127000600cc2a94027802616842c386330b4a0ee48d480050caa3efc341834319361ed4777860b0726206c41380eb06a2056c191831b22be3442011ca9d030d0056347802280270ce414f865513360a244d4851b0c7616941dc85a1105e209c4e691a90022004c00a89d0804749e426d8ac0802716941dc85a10caa0ce414f882f104e0a244d489cd0c6613b400940158be219244cd827d1cfe18044da83310a620bac0d58508802726fc4cd851b0c7619744b883d311a6054c1bc84cb136a17142988366800b00142d285a108260ee48d38ec1153a209c0a9811b02423f32002ca9d000a014c32088270e221bba007c02b00621ff2002c641000a16746f7400581c60014544400b842a2e22002c499005600c4071911f00a6195420a83dd02b60cbc18d81ed06e20014041929701d5001619d8322800703640f38125006d000600180011b19000e007806e8003002c6a58005000236240138d87087a344c011800f196e03ec0d78d43153a116400181e108e603ac26382b701250016011800f196e004c1f480051a5600f46c480fb00ee1acc3ba80271cc2361a009c00f196e004c6c182f30026360c0138d870182008c00280131a56360c6c584a7001e009c6c380151b1a0dec65b803d0016352c1cf87470e9e1d1435982cd0dba034c6a140158026360c0078cb7000200146958023098e13040c98d8b0976129c2038902802736246c780051a56003c65b803d0002009c6c3802308b203ec20780770d661dd40098d3f098e120c0398d8c8027008c0078cb71b1e103c0028d2b007a03ec03b86a90dae1ab454e800106fe002c6a5800323b63aa40eb8d431b1a11cc4e780470f75003e00080751b1636240138d87000a34ac0118d8300960dec1ff843b094e0e7c3a687871b1e00242744001860a002c6a580151a263624000801301f6003a009c0271b0e36146f2875b0d66002c6a580151a2600040028d2b004626f4007cf4f196d000600080051a5634fc08980271b0e36141be846100d2002c6a5809700261b643af86b70dbe109c0078d8d09e6350c0d78d130086029407980ab0d2e35f414a821d050a4bcc6bd400f9a7e000400986d90d6e003c020803f1a8501060058d4b000a34ac04d81af0692344c6be804301e6029201fc0231eb1003e6c280271b0e0df42308d3f000200fc1ec80130db21d7c21385810dbe37941f4800f000a34ac0898069012e000c62a8c591b2216bc27a8d5b00921a5c111804109de350a020c069004e361c04b80051a56044c1be80490d2e001469580490d9e1adc0058d4b004606bc0978d13047202aa009c0271b0e361469f8001007e37941f4837d08c2003c0028d2b022601a404b80230006474475490231b1a350c6c084f51ab6012400984270ec21a6411081fe8027000c04d8493004e004a01fc0051a56044c0138d8706fa118401180030ea61d5c3af8e37084e474475490231b1a350c6c0809b0926004e1929120801f34fc6c280271b0e00146958023196e00f41fb8de50eae1d6c71b86b3017e476a000cd3f1b1210e40028d2b0226009c6c38d8506fa01a40058d4b012e008c001843d0876344c6c190c9035e350c0e7800f020235f415382ab1b1635ec6ad800104423dfa007c1cf000a34ac0898d850016352c0138d87001e1b6436d86e90de2067415b84f31b1a078432b84771b220afc1628d7d054e35ea007c1cf000a34ac01191da8017008c00581cd1b1203fc2af81fd0dee00fc0058d890abe03fc00a8d130026360c00180410872016c05e800f013207bc0138d87000a34ac1bf80a9078e) (ReplayFast.packedGroup 6 0x3a4a03dc2190a5a43ec061407790360d3c03b86810d0639f430983f1147101de1a78695040501d61ee8e4709c21332039c51b047e0e6c0d8406f82460024881406ba47a049c1898235094901a6004864e809f15540bb401f803e43ec03488c70a36231400f863f00e21a2c70a401f91a6013c466801f119e4d0c89e8005072201ac0348b8d1192145491588c480d7234c02788cd25da1f743e087ad2686001489e86470b92162427e88d0803f234c009804f119a2344004857f0aea08d4002801f11aa191476590a30fba0e443e0806b07621622035c0690a1e203432184b7097e0994112401f809e004c46688d30012234400f8567003e01a446485110a2a232c46286851f31007e03488c700e2144c00f406980d201ac32a88d309c614a48a3847111a901ae02788cd21f6234c25a88cf0b9214d442188d480d319544698069009e233481888d50d0638c42c4913d168e233a034c0132562234c03592b300d2230495888d3009e2334004806b0ca61f9c3a180131afe22f42da823523422342035d2b111a614bc0358127095e138c095930080d74ac4469801300120bc2034c445009e2334468857f0cba1af429780090d1a234a027d2250caa013c034933d11a901a6335804f101a011a027c8d30a9e231427180710c8201a446a8683168e233c3238e5b0fba1f0469788c9124617bc02788d080d340c4469401f83e2232200ac01508d5003e00f800e80cf146c1a240658a263eea031c58b10f1017624b838a80b70fa420040598196218201dc5830c820efc01d85da80ab258402d823500aa260c4c880090752016402b405b80aa260c4c7899100120ea414f815700a2264c322805b21461f7417786430bd63f844c440598aea014428c92251311015e31b849c80ab25844c880cb0012055c4c98ecb0fba1f043d680510c8a35fc4a884fd131d014e54e827b153101460288a9300ae014a028c05113de113c1ab805700aa115c1d487a90e7e1f7402d8b0313163b7c02c8689097a174a02cc44f00ae015422b83a90f521f7402d8b030d3a39545b9890700b2290a02dc0091d95016602889ef00aa2b8409692050611015e02a8ae10a36144c02b8ad480ab015487d8b0280ab113c004805500722bb402c8af70a2214d202cc009265201562278ecb0fbe18dc0288ad5029a1e3c5764053889e0ea418f86c71605014632a8b0300a20cc402a868f15ee113c32280090c9e1f7c31b80530a6a2b54288805780722bb202ac0510662113c32280090c9e1f7c31b80530a6a2b542878f990cd2006c4304053829a41345764051889e0ea4105853100a22bdc347846d15c2165457685130d8d0146298903d0c19013e2c09100809701c434e404980e23d5a015c02b1482195453d8009009629440248057000d012602484b514ed012e32a8a7b001200ac091804914ee2904065850314ea12d403883ab000d00ae091804b14ea15fc0bb804914ee2d1c53e865514f619140048ecb086a00ac3ee823507221eb43e0804f07622942027c259096a001a025c04914ee05dc41e871302b6126475c4049809207cc2e889688093169c32a804914f620ec3ee87c114fa048c2c085f10bce41c43ec40498d0229ec31b8647108601c432787dd084a048a023c54501c1010e2468128808313ec0bc402785ea0972012c23f1369005e11f88d2802b00e42a340138026009400a8655002e004c5a388f711f6191c91288f311da146435a8122802f195400b40138caa23f401388fb01c2004c47a40278caa23ec31b801311ea489402083d725ee354c17688ed11ee009c47840418caa23ec00988f5008223bc2468f9510aa0bb4476800911e238d409184211be9010632a88fb002623d491288f30c8a196c13c8017801223ea00ac8f50026195447d40138c96004c325801511ee048c00485df11fa005c765818f0fc5004e47d8015002623da00ac1230afe23ec97687dd0fb61f046ff804111fa17c400a40418c8e00ac01288ed0736210c477401791f6191400b88d68077284c2d0403980761a3c01c8176807700ec358403f8eca271c511823b150500f62838c40800b147c002403b807600e401e8a99052200a424583cc807b1404014403b8a4219a431887fa807300e405d91d4807314142158501013e148406580bb10a2078435088a705923bda01ac549207900ae09180092145009e13e8122804b4e540d388fb102a2d1c47b86470012193c3ee87e70e86009417e8186804b23a409182e10d060d6c19893970a5e17bc2b9911111e900667df86a0802f048c0fc88be8027048c00991a911ea002432583231ad615fc5a388fd1d961f743e087db1bfe00542f78645214622fc11b865d0c6e204400b8331236e14c41158dc31ba20c946a282af0032121c08c862c802f17bc1358b4711fa36b418b866d045a373c1e484c71b7a372c1f6928111d50056839808a8027048c11a801311ea15fc21a8b4711f9004e3258009064631cc40a858322522d1c03088fd1d961f6c6ff80130bde022c1988315044e176a009d12900c2160c13585bf049a0dfc31a84990491003605a82b0800f001c3448e57000f2d5431b807100122d4c32e800716ae0d3c821902703320a0c21b92350fe6186c30e86470f2210bc2f780b70cfe43ac5a14007800e2d52005c5ef085d001e00480710a69001646f88f50476)) (q (ReplayFast.packedGroup 6 0xb4320801b049e0bdc01880130a0e2eec62090bd185605cc626403180361904127800918a2006c3208643007e00c402881b50951014601680090036190400284dd191500c600d8641005a001432184ab09ba1914004824f004231bc1b1831b02ba09b4320801b00da20a44b583510ca23f5c4d7402d803600849ba8fbd05a239c418e8eed0cc618c430583591a21008600d8031059e18c48f5810b004200b40448e4105fe056473d8149067900c6167801b04d2008401886a50c8608040a0889d1f7a39e2023c0830b5500e632a803900c600240328051001e1f743d687c100aa01bc2de81230c8a44c40348a3d008e13f411e40698a9a003a02ac03900ca01540284065a44a018e01c800f0fba18dc1d487a900e2016601b817680ab114c02a403980c648940288a4900b227c4120868f00722bcc1d4852900ca14c40348ae70a261a4c438857a80d348943478f9907090196031852900b227c491280510d1e292431e803915e60ea40328ae71f322b6458585151c26121c256406580c614a49128051149201644f8824100722bcc1d4851300fa1a4c0cc8127109215ea02cc063244a0144524803915e60ea42368ae70912144c7f0801b00b22b641b7849b02560a82031c17700722bcc57e8511149218f41d4800102ae2c3c29987f30f22018c20f88910c29018e01c8af300ca00dc57340398dc6292431e8039161600040288063006e111a031c3a90fda1efc17c405f8d42018a017c4d9005d00ee02f803a80c720cc37f405f869e39f41ef403b8c0a192c19185e480072804000ca0700ee017c54e803b0916000c145847726220c8c00080e08007000c54e83bf00761f82001c05f077e190454e93750c3200ec1b881590c660cd40a480030466183a02fc3bf0c822a7430c86330b0a017c124815b0995017e1df8641153a18642c1858500ee200c00186c10d12038200ad1550029012e02f8977009601dc552405f80be2aac556865b00c6019e03886c68097019c025405f955a018c003805f0a66348c550405f80be2a9c55682c70aa2192403180710c01012e02f8aa7009617344bb404b9552440c3d7865d0c72012c031c977244a2a940318067847e28ba031d1ad1556003c3ee87ad244a2a9402f8aa70b92019a02fc6551556018c9128aa5145e2aa4004800f0fba1eb402f910280cf440c5544063968e2ab432d80710caa1b1c555405f847e25da02ecfbf0495014e00787dd001218dc3d485350cbe00ca017c4df000d003e007805d18ca017c00792250012194c03486470c3e3b2c0178ba1175620ec0ba81f500cd00be912871b116e0f840319281005e0f2c01b8052805f00bc5ac8f5480bb0024329805f1d96003c02e8073096a31941c4405d80be003c91280090ca63b2c02884d909ca2d7c4a1857110e63fe4106805c80e701a432380090ca63b2c584883b09b235fc5b28067806e289a02fc4ed001f017c03380370012194c03486471d9601cc26f807f001e023c513407f811e27ca039c08f143d003e24686430a720f8475c8063001e057403980dd21f2154a039c48d030a222438d40678012194c03486471d96192c4418485027a05641f08eb900c64a6c24a81d91d7e036494087ea80bf002432980690c8e01dc421807100ce00ac00384d902ae017c5c58b930b6226ea033c07100ee002432980690c8e3b2c32584d509be14fc02f8ec3026626942d88b6080bf17f473e913b07c24ddc0ec83110999015e1cd823f00e618a431585990c2e019a023c337072e0e62019c0330caa2e22019ca73001200cc5be864b112e48940238b7500e22d3426a8c8d246900ce019805f142900ce004803316fa032c0198b7d053e08d401b87a31522015a019c9b70caa29cc2298b888027021c0098a0711fd005e1cd882b2385004e009808b1282023403f852f00661a0c00b80848067004c0458033011a021c03f922b1122087c305408d810e00cc347808d122e02ec4488429005102364a4808b128200cc497851508424c2c43a408b8116032c48b408b806624bc91289390a22252432f80130c7a207421087f30f2208c4492806500ee0ba2043c033088a1f0c48b894911ca24bc32f801302ee48944a086250afe1a9c3498627015a2492042c033125e197c00983570c7a24e428882e90d2619843f981270e661e4414d9306806700cc9c1894c806702145008039010a19ac40e803306e5021604288e50072004c40e8523035200cc03f8e7308da14f41969143051a1772042c9410072196c0098241010a0c2409389410026090448b8949078217a449240858072245c009863d0e6619840428519124a11b449c40858c763e2a041d14121e901fe48b89411292020c03f89248107250431c89491272245c28c865d0cc21ccc2bf80370c4a0c240cb862680ff005c1e0407b806e01c202fc0091afd01761bf92be80873bd415a40378a5a190c01b848d1c5e01ec1808250806f397c03d848d0c86010c01b86710c6900de02e904b091a06141d291cf026e00dc32190c51e95010e02e848d0c862abc021807b22150176296848d097204fc877848d0c86017402f8e7510d1017e02e913700be01ec87d848d0c860c6403f80830b1a3f3c88d83228107017c89b805d0b161c5203fc05f2305017602f864300b9017e877807b091a190c0ad904b00be3d541e38037218a) (q (ReplayFast.packedGroup 6 0x6c041821300d9006e137804300f6015c02540138016000400282fb0012027414183310026007400880910c92006a00ec00f00160a9c19281bf013a0bec33281350bfe182a00dc01102c60242009c35300b9002e0048001000a15fc5bf8283005e00dc038800b0c1d003e017800f069e281c0f7833100022dfc0378087006e0122007c1df001e0bd417d8a9d01d60d3c503803305c20cc40178001000a021c01b801300e209bc02185d90b9a00e40408010802700040028a070012021c01b802500e222441378059008608fc00d839504ae00d400888a10111003e0098a070646004c00782b51e620ac4192834b220e00040c4880903823bdc33280610c2211d4022400f8696003c009830d140e441c0ef80af0cae06bc05a80bb043600dc196818d051e01d402d80388027007c883800f03be281c00e8013043621f40828023004e1a0c02040278012197400080370042009c014803d02a100a6014883100c200c41e54027810a020c1d98072803b003c883820900022024010801d001200dc0388025004e3f54001802d07ba4a6a016c005007202341e18db31b62331c6db840f081a13c42108e6f0109009e88380a2804b078c115401d8042077c0078109140e441c7648809000200dc00e8079082a183c3a083830926417200ec039011a0f0c6d98db507e639c46d7801d20e9007e00082d7004e0ab400681af1f71003e347804d004900260168037001e00243718002801f002400185f30012000c8268331003e01ac091800f010e01c42cb803c801301a40178177001e013c275808b0a26048c03e81992082007c035800f009e022c033863b010e165c7ab8f8300fe07bc093803b0376158c2538448800b002400240138012004a008c0090021024600485ec811f0024292408d80120dba045c00924e10226004886a810f0024527408580122c6a041c00914ad01fe0048b3c80f7002454f407380122cc2037c009146d01b60048a6480d70024564406980122d9a033c009173101660048acc80ab00245a0405380122daa028c009151d013e0048bae808700244c0401f940e007a01dc0090c76003c5cc8baf149e000c9388050803f002402785571731003e01780090d06007c59e938300062e64288817725ea048c45c80771c6200145b3839b09120ecc68790d30026492c1c98fbf021d00260078009000205da007d225001300bc01d8177001201ec00787dd10ca18dc3d44009801200dc021403d8b7200f2004c02f007601c400480530a6a015422989ab052e267202ac00900760d02029c021008705dc31b85f300060024222800f0fba1f7c3d683610086053458c89f51ffa2652021c03b09d6144c029402383be1b142d14005800a06845614005804600b400280030cbe01640098a8100862e3c1d9805480870014001868509a600dc2fd81c3008614c497340599cbe2d7400280030912197c34180b1166a2dfc5d185fb1c261a7c29887c5168e19e42f785e2800b0b9456180050d06008e5d3802f0045015601b8b5c80872d7422683668047016432d8177006e008c226804880472e3c0fb89411502397c038844d03de015402c83570046010c428402397462cd43398f830c3a049c709802280b301641988329033241340018b8f00aa01f45ae4043971e2b0c29781990352069402a800300d20d6c1708067144202ec4538455008620b422840698e7e1cf43c58dff25a61f3a033c2e71585019632d85110a66212c3f6861d0f121f3a031c63d0fd901562aa8531207a060a028c4890a2e0512026c56d0485011616e8417007100160028d2e807f00142ed403d800a458a019c00523d900c60028f54804b00143344023a2f6000a00ac1a90007195400180250065000e0168001000a000c00787db1bfe1f743e0801524ee3f843d680090c8a19ac0118b7709fa03140294023800a3f84001865b096a019a00ac0050dde00dc0028fe100e20004001800f0fba1de439587ad0012008c5bc8123002a2d2408e806a8047000c00787dd0cb62c940118122804b00ec00140238dca2d22001ca7100062dec0128b8500062dec0168023164e0f0401b8b4a805f00147f0402d800a1bba011c4450043001405d852f002a114200fce15000b0014068401b848e09fa002c0050036007c0ae80210c5e170c1f28a9d06a1007e00d800506320d8c18d401b84ae00141ab82e10c7e008c1b1836d063a0c3c00d8c77187630740e5802d0026007c0a5800f0db61f8c37b870d009a0a02016c6670cc6059c0b08bd11f4e065200dc023061e001418e836d0c8218fc00480130036093c2838c2b1822059c0b08bbb1f4e2fea011cc730012006c320863f049e00f2002c2170c7e001416882cf1471001601086410c62006c5148eed049e396417f8a6d12b203b4002815f02b2417c75c803900462ec45dd8bb9176a2f2c022857d039211ec60280a48047006c72c8a6d1452256400281590c62008475c80390c82093c0118c4b081a3132011c63100423ae401c8e5920be29b451486410c7e190c283802f104204e464384cd08063d7463d40058c82093c31f832319522ef4618803f0009008654e80230042042c80040238042042c00d8a2d030e039c3318ac08043008401680230c7e006c320824f177a32a4191800500620434618803f82e631ba018d08b0629008e17e80230c7e) (ReplayFast.packedGroup 4 0x19540178177001a00bc00a801303320004010800300e614cc01b807d0109000e00080090042003c32d80050f12018c00140058842411c8e18037000d000600080050c7200840478055001600242bf801508424b5c0cc8009006e00443644015802a004e005832880231224029400f8a221454039400380160c9c141800b001e4134001800d005e00dc036802b00120004002857f00a20ca44488199008e020a007c00b005e0e74006c541001a1a0c30586030c260e4c350400d80ee442a005c037140e002c00682ad0566028417089fb004200bc03883310012000432e8005001e1ac4001832d0332006c00f8421002d003e005800d055a43bc1a98018801b002c00683530002442c7df805e801b00bc11a802100e2002c19880090002021c002800d00220cb40cc81a90006006c00e807300aa020c03185f10cdd003600586b10016281c198802f004208d40048001010e12c400289fb00e2000c0098199001e0034170801b003a007e6fd807a803b1224311401b93f6001c03280528027002c196400f801600048858687007e089c0078135046620ca007c5ff07ca1012005c00f064a214400582a705c2002432e8325001e0cc45038001000a06fc0dd850f0a5a148c09380030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32871 : (runProg 6 (evenMask 217) (s32871,get4 s32871 0) p32871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h54 h64 h78 h84 h90 h91 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z785 78),Z5270,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1830,(R Z6130 u28 28),Z1830,Z1830⟩,(R u120 Z2858 120)⟩,⟨⟨Z182,Z4585,Z182,Z182⟩,⟨(R Z995 u28 28),(R Z5406 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2054 u56 56),(R Z6638 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z344 7),Z4838,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,Z5693,Z1296,Z1296⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,Z3498⟩,⟨⟨Z577,(R Z5125 u84 84),Z577,Z577⟩,⟨(R u65 Z1692 65),Z5830,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z7588 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6238,Z1879,Z1879⟩,(R u57 Z2942 57)⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),Z5609,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2140,Z6780,Z2140,Z2140⟩,Z3331⟩,⟨⟨(R u65 Z424 65),Z4863,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1430 91),Z5726,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2382 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5150 u84 84),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1735,Z5856,Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7650 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4295 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5356 u90 90),Z882,Z882⟩,⟨Z1937,(R Z6362 u28 28),Z1937,Z1937⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z306 7),(R Z4755 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5639 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),(R Z6819 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3382⟩,⟨⟨(R Z490 u90 90),Z4892,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u93 Z1583 93),Z5752,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2431,(R (R Z7253 u28 28) u108 108),Z2431,Z2431⟩,Z3616⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5177 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1758,Z5986,Z1758,Z1758⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7755 u28 28) u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u27 27),(R Z5377 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),(R Z6478 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4779,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2260,(R (R Z6876 u104 104) u116 116),Z2260,Z2260⟩,Z3430⟩,⟨⟨Z547,(R (R Z5076 u84 84) u90 90),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5779 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z7499 u116 116),Z2467,Z2467⟩,Z3665⟩,⟨⟨(R u71 Z740 71),(R Z5206 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1799 107),(R Z6062 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2692 u56 56),(R (R Z7813 u108 108) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3978 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z795 78),Z5275,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1834,(R Z6150 u104 104),Z1834,Z1834⟩,(R u120 Z2913 120)⟩,⟨⟨(R Z190 u84 84),Z4630,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,(R Z5411 u90 90),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z365 71),Z4844,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5701,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),Z6898,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩,⟨⟨Z584,(R Z5131 u84 84),Z584,Z584⟩,⟨(R u65 Z1700 65),Z5837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4168 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5308 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6258,Z1898,Z1898⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z271 u14 14),Z4676,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1108,(R Z5613 u117 117),Z1108,Z1108⟩,⟨Z2154,Z6795,Z2154,Z2154⟩,Z3351⟩,⟨⟨Z450,Z4876,Z450,Z450⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5731,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7096,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3563⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5155 u84 84),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1743,(R Z5864 u117 117),Z1743,Z1743⟩,⟨Z2619,(R (R Z7695 u28 28) u116 116),Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4300 u90 90) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z5361 u90 90),Z897,Z897⟩,⟨(R Z1950 u54 54),Z6378,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z315 7),(R Z4760 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5648 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6841 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3388⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4899 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1589,(R Z5764 u117 117),Z1589,Z1589⟩,⟨(R u107 Z2438 107),(R Z7409 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩,⟨⟨(R u7 Z710 7),(R Z5185 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨Z2668,(R (R Z7763 u28 28) u108 108),Z2668,Z2668⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5390 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z332 71),(R Z4786 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,Z5671,Z1196,Z1196⟩,⟨(R Z2266 u43 43),(R Z6881 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3443⟩,⟨⟨Z553,(R (R Z5081 u84 84) u90 90),Z553,Z553⟩,⟨Z1641,(R Z5785 u117 117),Z1641,Z1641⟩,⟨(R Z2478 u64 64),(R Z7520 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3677⟩,⟨⟨(R u71 Z748 71),Z5246,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨(R Z2743 u54 54),(R Z7821 u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3985 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z799 78),(R Z5288 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1838,Z6178,Z1838,Z1838⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),Z5588,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2117 121),(R Z6721 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z387,Z4852,Z387,Z387⟩,⟨(R u91 Z1384 91),Z5709,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2351 62),(R Z6942 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨(R Z595 u108 108),(R Z5136 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨Z2576,(R Z7596 u28 28),Z2576,Z2576⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4187 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5344 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R Z6310 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u78 Z288 78),Z4702,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5626,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2161,(R Z6804 u116 116),Z2161,Z2161⟩,Z3357⟩,⟨⟨(R Z462 u14 14),Z4882,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨Z2401,(R (R Z7133 u28 28) u108 108),Z2401,Z2401⟩,Z3569⟩,⟨⟨(R u78 Z682 78),(R Z5167 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨Z2632,(R Z7742 u28 28),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4474,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5366 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6394 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4764 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5655,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6856,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3415⟩,⟨⟨(R u91 Z522 91),(R Z5061 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u93 Z1594 93),Z5769,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2446 107),(R Z7447 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5192 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R Z6022 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2675,(R (R Z7768 u28 28) u116 116),Z2675,Z2675⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5395 u90 90),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z6558 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4791 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1208 u56 56),(R Z5683 u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2306,Z6886,Z2306,Z2306⟩,Z3449⟩,⟨⟨Z561,(R (R Z5086 u84 84) u90 90),Z561,Z561⟩,⟨(R Z1655 u94 94),(R Z5819 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7559 u104 104) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3692⟩,⟨⟨Z765,Z5256,Z765,Z765⟩,⟨Z1822,(R Z6094 u116 116),Z1822,Z1822⟩,⟨Z2836,(R (R Z7828 u108 108) u116 116),Z2836,Z2836⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4031,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z803,Z5293,Z803,Z803⟩,⟨(R (R Z1867 u104 104) u116 116),Z6198,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5597,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6744 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3321⟩,⟨⟨(R u1 Z404 1),Z4858,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z5713 u117 117),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u62 Z2362 62),(R Z6994 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3530⟩,⟨⟨Z599,(R Z5142 u84 84),Z599,Z599⟩,⟨Z1726,(R Z5848 u117 117),Z1726,Z1726⟩,⟨(R Z2585 u54 54),(R (R Z7625 u104 104) u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3754⟩⟩,⟨⟨⟨Z35,(R Z4282 u90 90),Z35,Z35⟩,⟨Z869,(R Z5351 u90 90),Z869,Z869⟩,⟨Z1924,(R Z6334 u108 108),Z1924,Z1924⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z292,(R Z4716 u117 117),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5634 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u108 108),(R Z6813 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3375⟩,⟨⟨(R u78 Z477 78),Z4887,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5745,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2426 u43 43),(R Z7159 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3611⟩,⟨⟨(R u78 Z693 78),(R Z5172 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1754,Z5970,Z1754,Z1754⟩,⟨Z2652,(R (R Z7746 u28 28) u116 116),Z2652,Z2652⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R Z5372 u90 90),Z924,Z924⟩,⟨(R u7 Z1981 7),(R Z6411 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u71 Z324 71),Z4774,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6864 u104 104),Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5067 u84 84),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨Z2458,Z7490,Z2458,Z2458⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R Z5200 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z6034,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2682,(R Z7801 u116 116),Z2682,Z2682⟩,Z3854⟩⟩,⟨⟨⟨Z164,Z4581,Z164,Z164⟩,⟨Z983,(R (R Z5399 u90 90) u117 117),Z983,Z983⟩,⟨Z2032,(R Z6610 u104 104),Z2032,Z2032⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4795 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),Z5688,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,Z6890,Z2318,Z2318⟩,Z3472⟩,⟨⟨(R Z572 u28 28),(R Z5119 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5824 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z7566 u116 116),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3708⟩,⟨⟨Z778,Z5261,Z778,Z778⟩,⟨Z1826,Z6110,Z1826,Z1826⟩,⟨(R Z2848 u56 56),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z787 78),Z5271,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,(R u120 Z2859 120)⟩,⟨⟨Z185,Z4586,Z185,Z185⟩,⟨Z1023,(R Z5407 u90 90),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R Z6646 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z361 71),Z4839,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5696,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,Z6895,Z2339,Z2339⟩,Z3501⟩,⟨⟨Z578,(R Z5127 u84 84),Z578,Z578⟩,⟨(R u65 Z1694 65),Z5831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z7589 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4152 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z5302,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1885,Z6242,Z1885,Z1885⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z268 u14 14),Z4667,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5610,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2147,(R Z6783 u28 28),Z2147,Z2147⟩,Z3333⟩,⟨⟨(R u65 Z431 65),(R Z4864 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5727,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7027 u104 104) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3547⟩,⟨⟨(R u78 Z629 78),(R Z5151 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1738,(R Z5858 u117 117),Z1738,Z1738⟩,⟨(R Z2611 u118 118),(R (R Z7692 u28 28) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4297 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z5357 u90 90),Z884,Z884⟩,⟨(R Z1945 u54 54),Z6366,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z309 7),(R Z4756 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5641,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2228 107),(R Z6829 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3384⟩,⟨⟨Z493,Z4893,Z493,Z493⟩,⟨(R u91 Z1585 91),Z5761,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2432 107),(R Z7322 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3619⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5178 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1759,(R Z5990 u28 28),Z1759,Z1759⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z7757 u28 28) u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z5378 u90 90) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),(R Z6486 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z329 71),(R Z4780 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,Z5667,Z1183,Z1183⟩,⟨Z2261,(R Z6878 u108 108),Z2261,Z2261⟩,Z3433⟩,⟨⟨Z548,(R (R Z5077 u84 84) u90 90),Z548,Z548⟩,⟨Z1637,Z5781,Z1637,Z1637⟩,⟨Z2472,Z7500,Z2472,Z2472⟩,Z3670⟩,⟨⟨(R u71 Z742 71),(R Z5207 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),Z6066,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z7814 u108 108),Z2735,Z2735⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3979 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z796 78),Z5276,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1835,(R Z6154 u108 108),Z1835,Z1835⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨⟨(R Z191 u84 84),Z4631,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1049 u29 29),(R (R Z5413 u90 90) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2100 57),(R (R Z6694 u108 108) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z366 71),(R Z4845 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1372 91),(R Z5703 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u125 125),(R Z6899 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3509⟩,⟨⟨Z586,(R Z5132 u84 84),Z586,Z586⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4171 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5309 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6294,Z1899,Z1899⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z272 u14 14),Z4686,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1114,Z5615,Z1114,Z1114⟩,⟨Z2157,(R Z6796 u28 28),Z2157,Z2157⟩,Z3352⟩,⟨⟨Z454,Z4877,Z454,Z454⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5732,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z7097 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨(R u93 Z644 93),(R Z5156 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1744,(R Z5865 u117 117),Z1744,Z1744⟩,⟨Z2620,(R (R Z7737 u28 28) u108 108),Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5362 u90 90),Z909,Z909⟩,⟨Z1957,(R Z6382 u104 104),Z1957,Z1957⟩,Z3071⟩,⟨⟨(R u7 Z316 7),(R Z4761 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5649 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z6844 u28 28) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3390⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4900 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5766,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u107 Z2439 107),(R Z7413 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R Z5186 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,(R Z6010 u104 104),Z1763,Z1763⟩,⟨Z2669,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2669,Z2669⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4565,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z5391 u90 90),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z6546 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨(R u71 Z333 71),(R Z4787 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),Z5680,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,(R Z6883 u116 116),Z2295,Z2295⟩,Z3445⟩,⟨⟨Z555,(R (R Z5082 u84 84) u90 90),Z555,Z555⟩,⟨Z1642,Z5788,Z1642,Z1642⟩,⟨(R Z2480 u64 64),(R (R Z7529 u28 28) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),Z5250,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z6082 u104 104),Z1819,Z1819⟩,⟨(R Z2744 u54 54),Z7822,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3986 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z800 78),Z5290,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),Z5592,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z389 1),Z4853,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5710,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u62 Z2354 62),(R Z6961 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨(R Z596 u108 108),(R Z5137 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1720,(R Z5843 u117 117),Z1720,Z1720⟩,⟨(R Z2581 u54 54),Z7612,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4226,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z859 u89 89),(R Z5345 u90 90),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1921 u117 117),Z6314,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨Z289,Z4703,Z289,Z289⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5628 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2162,Z6805,Z2162,Z2162⟩,Z3359⟩,⟨⟨(R u78 Z467 78),Z4883,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1562,Z5737,Z1562,Z1562⟩,⟨Z2404,(R (R Z7135 u28 28) u116 116),Z2404,Z2404⟩,Z3570⟩,⟨⟨(R u78 Z683 78),(R (R Z5168 u84 84) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨Z2634,(R (R Z7743 u28 28) u104 104),Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4485,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z5367 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1975 u118 118),Z6398,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4766 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5656,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,(R Z6858 u104 104),Z2253,Z2253⟩,Z3417⟩,⟨⟨(R u107 Z523 107),(R Z5062 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1595 93),(R Z5770 u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2451,(R (R Z7448 u28 28) u104 104),Z2451,Z2451⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5196 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6029,Z1788,Z1788⟩,⟨Z2676,(R Z7772 u108 108),Z2676,Z2676⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4571,Z141,Z141⟩,⟨Z977,(R Z5396 u90 90),Z977,Z977⟩,⟨(R u71 Z2021 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4792 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5685,Z1210,Z1210⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z564,(R (R Z5087 u84 84) u90 90),Z564,Z564⟩,⟨(R Z1656 u94 94),Z5821,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2503 u108 108),(R Z7561 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3694⟩,⟨⟨Z768,Z5257,Z768,Z768⟩,⟨Z1823,Z6098,Z1823,Z1823⟩,⟨Z2839,(R Z7834 u104 104),Z2839,Z2839⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R Z5294 u117 117),Z809,Z809⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6218 u108 108),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4652,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5600,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6746 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5715,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u62 Z2365 62),(R Z6995 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5146 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1729,(R Z5849 u117 117),Z1729,Z1729⟩,⟨(R Z2586 u54 54),(R Z7630 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4286 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R Z5352 u90 90),Z875,Z875⟩,⟨Z1925,(R Z6342 u116 116),Z1925,Z1925⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u78 Z293 78),Z4732,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u108 108),Z6815,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3376⟩,⟨⟨(R u78 Z479 78),Z4888,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5746,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u107 Z2428 107),(R Z7192 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3613⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5173 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨Z2655,(R (R Z7750 u28 28) u108 108),Z2655,Z2655⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u27 27),(R Z5374 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),(R Z6434 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z325 71),Z4776,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5662,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,(R Z6865 u108 108),Z2257,Z2257⟩,Z3425⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5069 u84 84) u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z7491 u28 28),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R Z5201 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1793 107),Z6042,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2686,(R (R Z7808 u104 104) u108 108),Z2686,Z2686⟩,Z3858⟩⟩,⟨⟨⟨Z165,Z4582,Z165,Z165⟩,⟨Z986,(R Z5401 u90 90),Z986,Z986⟩,⟨Z2041,(R Z6614 u108 108),Z2041,Z2041⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4797 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1224 120),(R Z5689 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2319,(R Z6891 u28 28),Z2319,Z2319⟩,Z3475⟩,⟨⟨Z573,(R Z5120 u84 84),Z573,Z573⟩,⟨(R u1 Z1666 1),Z5826,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z7568 u28 28),Z2507,Z2507⟩,Z3710⟩,⟨⟨(R Z779 u14 14),Z5266,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1827,Z6114,Z1827,Z1827⟩,(R Z2850 u56 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z788 78),Z5272,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,(R u120 Z2860 120)⟩,⟨⟨(R Z188 u84 84),Z4587,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1030,(R (R Z5408 u90 90) u117 117),Z1030,Z1030⟩,⟨(R Z2056 u56 56),(R Z6658 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z362 71),Z4842,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5697,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z6896 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨Z580,(R Z5128 u84 84),Z580,Z580⟩,⟨(R u65 Z1695 65),(R Z5833 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4161 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6246,Z1893,Z1893⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z269 u14 14),Z4668,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1103,Z5611,Z1103,Z1103⟩,⟨Z2149,(R Z6791 u116 116),Z2149,Z2149⟩,Z3337⟩,⟨⟨(R Z436 u89 89),Z4866,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 Z1487 93),(R Z5728 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2386 126),(R Z7043 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5152 u84 84),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1740,(R Z5859 u117 117),Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7693 u28 28) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4298 u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,(R Z5358 u90 90),Z885,Z885⟩,⟨Z1946,Z6370,Z1946,Z1946⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z310 7),(R Z4757 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z5642,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2230 107),(R Z6837 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3385⟩,⟨⟨(R Z514 u27 27),Z4896,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1586 91),Z5762,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2433 107),(R (R Z7360 u28 28) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3620⟩,⟨⟨Z705,(R Z5181 u84 84),Z705,Z705⟩,⟨Z1760,Z5994,Z1760,Z1760⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R (R Z7759 u28 28) u104 104) u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4535,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z958 91),(R Z5380 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1993 7),(R Z6526 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z330 71),Z4782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,(R Z5668 u117 117),Z1184,Z1184⟩,⟨Z2262,(R (R Z6879 u108 108) u116 116),Z2262,Z2262⟩,Z3437⟩,⟨⟨Z550,(R (R Z5078 u84 84) u90 90),Z550,Z550⟩,⟨Z1638,Z5782,Z1638,Z1638⟩,⟨(R Z2475 u64 64),(R Z7512 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3672⟩,⟨⟨(R u71 Z745 71),Z5239,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),Z6070,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2740 u54 54),(R Z7818 u104 104),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3980 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z797 78),Z5285,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1836,(R Z6162 u116 116),Z1836,Z1836⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R Z192 u84 84),Z4632,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1051 93),(R (R Z5414 u90 90) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6695 u108 108) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z368 71),Z4847,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R Z5704 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2347 u125 125),Z6900,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3512⟩,⟨⟨Z589,(R Z5133 u84 84),Z589,Z589⟩,⟨(R u65 Z1703 65),(R Z5839 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R Z7594 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6298,Z1902,Z1902⟩,(R u57 Z2948 57)⟩,⟨⟨Z286,Z4688,Z286,Z286⟩,⟨(R (R Z1124 u94 94) u118 118),Z5616,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2159,(R Z6801 u104 104),Z2159,Z2159⟩,Z3353⟩,⟨⟨Z456,(R Z4879 u117 117),Z456,Z456⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5733,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7105 u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3566⟩,⟨⟨(R u78 Z679 78),(R Z5165 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1746,Z5868,Z1746,Z1746⟩,⟨Z2623,(R (R Z7739 u28 28) u116 116),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5363 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6386 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4762 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5652,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z6846 u28 28) u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3412⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4903,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5767,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u107 Z2440 107),(R Z7421 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3637⟩,⟨⟨(R u7 Z714 7),(R (R Z5188 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,(R Z6014 u108 108),Z1764,Z1764⟩,⟨Z2670,(R (R Z7765 u28 28) u108 108),Z2670,Z2670⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4566,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z5392 u90 90),Z973,Z973⟩,⟨(R u71 Z2016 71),(R (R Z6550 u28 28) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231⟩,⟨⟨Z334,(R Z4788 u90 90),Z334,Z334⟩,⟨(R Z1206 u56 56),Z5681,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2297,Z6884,Z2297,Z2297⟩,Z3446⟩,⟨⟨Z557,(R (R Z5083 u84 84) u90 90),Z557,Z557⟩,⟨Z1649,Z5817,Z1649,Z1649⟩,⟨Z2484,(R Z7535 u108 108),Z2484,Z2484⟩,Z3690⟩,⟨⟨(R u71 Z751 71),Z5251,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z6086 u108 108),Z1820,Z1820⟩,⟨Z2745,(R (R Z7823 u104 104) u108 108),Z2745,Z2745⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3988 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z801,Z5291,Z801,Z801⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6186,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4646,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5593,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6737,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3318⟩,⟨⟨(R u1 Z392 1),Z4854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5711,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R u62 Z2356 62),(R Z6972 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨(R Z597 u108 108),(R Z5138 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R Z2582 u54 54),(R Z7621 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5348 u90 90) u117 117),Z864,Z864⟩,⟨(R Z1922 u117 117),Z6318,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,⟨⟨(R u78 Z290 78),Z4704,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5630,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,Z3372⟩,⟨⟨Z470,Z4884,Z470,Z470⟩,⟨Z1563,Z5741,Z1563,Z1563⟩,⟨Z2411,(R Z7154 u108 108),Z2411,Z2411⟩,Z3606⟩,⟨⟨(R u78 Z687 78),(R Z5170 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1752,Z5962,Z1752,Z1752⟩,⟨Z2635,(R (R Z7744 u28 28) u108 108),Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4486,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6409 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u71 Z321 71),(R Z4767 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5657,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z6859 u108 108),Z2254,Z2254⟩,Z3420⟩,⟨⟨(R u91 Z525 91),(R Z5063 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1598 91),Z5772,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2454,(R (R Z7449 u28 28) u108 108),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R Z5197 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),Z6030,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2680,(R Z7798 u104 104),Z2680,Z2680⟩,Z3833⟩⟩,⟨⟨⟨Z162,(R Z4573 u117 117),Z162,Z162⟩,⟨Z980,(R Z5397 u90 90),Z980,Z980⟩,⟨(R u71 Z2022 71),(R Z6586 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4793 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),Z5686,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2313,Z6888,Z2313,Z2313⟩,Z3470⟩,⟨⟨(R Z569 u28 28),(R Z5115 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1658 u94 94),Z5822,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2504 u104 104),(R Z7563 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3696⟩,⟨⟨Z776,Z5258,Z776,Z776⟩,⟨Z1824,Z6102,Z1824,Z1824⟩,⟨Z2840,(R (R Z7838 u108 108) u116 116),Z2840,Z2840⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4044,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z5296,Z811,Z811⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6226 u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4655,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5601,Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1426 91),Z5716,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2377 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩,⟨⟨(R Z625 u29 29),(R Z5147 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1732,Z5852,Z1732,Z1732⟩,⟨Z2596,(R Z7632 u116 116),Z2596,Z2596⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R Z5353 u90 90),Z877,Z877⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z296,(R Z4751 u84 84),Z296,Z296⟩,⟨(R u7 Z1137 7),Z5637,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6816 u116 116),Z2187,Z2187⟩,Z3378⟩,⟨⟨Z481,Z4889,Z481,Z481⟩,⟨(R u93 Z1581 93),(R Z5748 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2429,Z7196,Z2429,Z2429⟩,Z3614⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5174 u84 84) u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨Z2658,(R (R Z7752 u28 28) u116 116),Z2658,Z2658⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R Z5375 u90 90),Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z6442 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4777,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5664,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,(R Z6867 u116 116),Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5071 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5777,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z7496 u104 104),Z2461,Z2461⟩,Z3661⟩,⟨⟨(R u71 Z736 71),(R Z5203 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1796 107),Z6046,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2689 u56 56),(R (R Z7810 u104 104) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨Z166,Z4583,Z166,Z166⟩,⟨Z989,(R Z5402 u90 90),Z989,Z989⟩,⟨Z2052,(R Z6622 u116 116),Z2052,Z2052⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),(R Z4798 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1228 120),Z5691,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z6892,Z2320,Z2320⟩,Z3488⟩,⟨⟨Z574,(R Z5121 u84 84),Z574,Z574⟩,⟨(R u1 Z1672 1),Z5827,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R Z780 u14 14),Z5267,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,(R u120 Z2856 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R Z5273 u117 117),Z791,Z791⟩,⟨Z1833,Z6142,Z1833,Z1833⟩,(R Z2877 u117 117)⟩,⟨⟨Z189,Z4626,Z189,Z189⟩,⟨(R Z1044 u29 29),(R Z5410 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2083,(R (R Z6674 u104 104) u108 108),Z2083,Z2083⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z363 71),Z4843,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),Z5700,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2344 u125 125),(R Z6897 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩,⟨⟨Z583,(R Z5130 u84 84),Z583,Z583⟩,⟨(R u65 Z1698 65),(R Z5834 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4162 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z6254 u28 28),Z1894,Z1894⟩,(R u57 Z2945 57)⟩,⟨⟨Z270,Z4675,Z270,Z270⟩,⟨Z1105,Z5612,Z1105,Z1105⟩,⟨Z2151,Z6793,Z2151,Z2151⟩,Z3341⟩,⟨⟨Z440,Z4867,Z440,Z440⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5730,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z7091 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3551⟩,⟨⟨(R u78 Z632 78),(R (R Z5153 u84 84) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1741,Z5862,Z1741,Z1741⟩,⟨Z2613,(R Z7694 u28 28),Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,(R (R Z5359 u90 90) u117 117),Z887,Z887⟩,⟨(R Z1949 u54 54),Z6374,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),(R Z4758 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),(R Z6840 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),Z4897,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1588,Z5763,Z1588,Z1588⟩,⟨(R u107 Z2434 107),Z7398,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R Z5182 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R Z2665 u123 123),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4562,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z961 91),(R Z5381 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1995 7),(R Z6534 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z331 71),Z4783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,Z5670,Z1193,Z1193⟩,⟨(R Z2264 u43 43),(R Z6880 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3441⟩,⟨⟨Z551,(R (R Z5080 u84 84) u90 90),Z551,Z551⟩,⟨Z1640,(R Z5784 u117 117),Z1640,Z1640⟩,⟨(R Z2477 u64 64),Z7519,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3675⟩,⟨⟨(R u71 Z746 71),Z5242,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z6074,Z1814,Z1814⟩,⟨(R Z2741 u54 54),Z7820,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3982,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z798 78),Z5287,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1837,Z6174,Z1837,Z1837⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨⟨Z194,(R Z4635 u117 117),Z194,Z194⟩,⟨(R u93 Z1054 93),(R Z5417 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z386 u104 104),Z4848,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1375 91),Z5707,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2348,(R Z6936 u28 28),Z2348,Z2348⟩,Z3517⟩,⟨⟨(R Z594 u108 108),(R (R Z5134 u84 84) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z7595 u28 28) u116 116),Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5342 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6302,Z1919,Z1919⟩,(R u121 Z2951 121)⟩,⟨⟨(R u78 Z287 78),(R Z4695 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1125 u118 118),Z5625,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2160,Z6803,Z2160,Z2160⟩,Z3355⟩,⟨⟨(R Z461 u14 14),Z4881,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5734 u117 117),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7126 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3568⟩,⟨⟨(R u78 Z680 78),(R Z5166 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1749,(R Z5871 u117 117),Z1749,Z1749⟩,⟨Z2630,(R Z7741 u28 28),Z2630,Z2630⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5365 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6390,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4763 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5653,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6852 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3413⟩,⟨⟨Z520,(R (R Z5057 u84 84) u90 90),Z520,Z520⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5768,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u107 Z2444 107),(R Z7434 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3641⟩,⟨⟨(R u7 Z716 7),(R (R Z5189 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨Z2674,(R (R Z7766 u28 28) u116 116),Z2674,Z2674⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4567,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R (R Z5393 u90 90) u117 117),Z974,Z974⟩,⟨(R u71 Z2018 71),(R (R Z6554 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4789 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),Z5682,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2304,Z6885,Z2304,Z2304⟩,Z3447⟩,⟨⟨Z559,(R (R (R Z5084 u84 84) u90 90) u117 117),Z559,Z559⟩,⟨(R Z1653 u94 94),Z5818,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2501 u104 104) u108 108),Z7554,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3691⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨Z1821,Z6090,Z1821,Z1821⟩,⟨Z2825,(R (R Z7825 u104 104) u116 116),Z2825,Z2825⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,Z5292,Z802,Z802⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6194 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4648,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5596,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3319⟩,⟨⟨(R u1 Z398 1),Z4857,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z5712,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u62 Z2360 62),(R Z6993 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3528⟩,⟨⟨(R Z598 u108 108),(R Z5141 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1724,Z5846,Z1724,Z1724⟩,⟨Z2584,Z7622,Z2584,Z2584⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z868,(R Z5350 u90 90),Z868,Z868⟩,⟨(R Z1923 u117 117),(R Z6330 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u78 Z291 78),Z4707,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1129,Z5632,Z1129,Z1129⟩,⟨(R Z2183 u108 108),(R Z6808 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3373⟩,⟨⟨(R u78 Z473 78),(R Z4885 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1578 u27 27),Z5742,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2423 u43 43),(R Z7158 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩,⟨⟨(R u78 Z689 78),(R Z5171 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨Z2651,(R Z7745 u28 28),Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4490,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5371 u90 90),Z917,Z917⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u71 Z322 71),(R Z4768 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5658,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,(R Z6861 u116 116),Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u107 Z526 107),(R Z5066 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨Z2455,(R (R Z7451 u28 28) u116 116),Z2455,Z2455⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R Z5198 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z6031,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2681,(R Z7799 u108 108),Z2681,Z2681⟩,Z3837⟩⟩,⟨⟨⟨Z163,(R Z4575 u117 117),Z163,Z163⟩,⟨Z982,(R Z5398 u90 90),Z982,Z982⟩,⟨(R u71 Z2023 71),(R Z6594 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3257⟩,⟨⟨(R u7 Z339 7),(R Z4794 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),Z5687,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2316,Z6889,Z2316,Z2316⟩,Z3471⟩,⟨⟨(R Z571 u28 28),(R Z5117 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1659,Z5823,Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7564 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3707⟩,⟨⟨Z777,Z5260,Z777,Z777⟩,⟨Z1825,Z6106,Z1825,Z1825⟩,⟨Z2843,(R Z7842 u116 116),Z2843,Z2843⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z5297,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),Z5606,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,Z6779,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z4862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),Z5725,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2380 126),(R (R Z6997 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u78 Z626 78),(R Z5149 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7648 u28 28) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4290 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z5355 u90 90),Z879,Z879⟩,⟨Z1931,Z6354,Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4752 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5638,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u108 108),Z6817,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3380⟩,⟨⟨(R u78 Z484 78),(R Z4890 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u93 Z1582 93),(R Z5749 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2430,(R Z7217 u28 28),Z2430,Z2430⟩,Z3615⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5176 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1757,Z5982,Z1757,Z1757⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7754 u28 28) u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u27 27),(R Z5376 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1987 7),(R Z6454 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5665,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R (R Z6874 u104 104) u108 108),Z2259,Z2259⟩,Z3428⟩,⟨⟨Z546,(R Z5072 u84 84),Z546,Z546⟩,⟨(R (R Z1631 u28 28) u64 64),Z5778,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z7498,Z2463,Z2463⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R (R Z5204 u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z6050,Z1797,Z1797⟩,⟨(R Z2691 u56 56),(R Z7812 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨Z180,Z4584,Z180,Z180⟩,⟨(R Z992 u28 28),(R (R Z5404 u90 90) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2053 u56 56),(R Z6634 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4836,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5692,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,Z3489⟩,⟨⟨Z575,(R Z5122 u84 84),Z575,Z575⟩,⟨(R u65 Z1689 65),(R Z5828 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z7586 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨Z783,Z5269,Z783,Z783⟩,⟨Z1829,Z6122,Z1829,Z1829⟩,(R u120 Z2857 120),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32871 ok32871)
