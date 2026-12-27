import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3489988615) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 9371972904725949218860) (lf 55528088969251) (lf 55528088969251)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 1666396739890462770) (lf 127555698294832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 15704342539) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 16711868629) (lf 792708305771692040) (lf 16711868629) (lf 16711868629)) (lf 139654621692128)) (node (node (lf 1812127763) (lf 1035913683047612444) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 13690830920) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 76970512121868) (lf 15101321425) (lf 15101321425)) (lf 3375413)) (node (node (lf 8043492070650799079562) (lf 15435874344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453701) (lf 139654083887216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7674593220167616217120) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375461))) (node (node (node (lf 1204359) (lf 11543085063) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 14227767348) (lf 30239321546787) (lf 30239321546787)) (node (lf 123709085556881) (lf 6124949611188743929864) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 15570763844) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 128651921014856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 1144046255204073524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245066955) (lf 936823494653018120) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 10182981046450943836164) (lf 116558702215196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 126457528238156) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 101165002440724) (lf 15772459235) (lf 15772459235)) (lf 3227973)) (node (node (lf 87971467575436) (lf 1080990361923141672) (lf 87971467575436) (lf 87971467575436)) (node (lf 113813212455107) (lf 1080983764853276744) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897071) (lf 1071944679626932256) (lf 62129856897071) (lf 62129856897071)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 963870384875814966) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 131948912115764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 8191020976244990836744) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 122052099489860) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 1144030862041055243) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 9150548930943806783542) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701903) (lf 5903624713299868942348) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)) (node (node (lf 14429642899) (lf 8265123215508996046876) (lf 14429642899) (lf 14429642899)) (node (lf 1144019321196232862) (lf 125358687682646) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127558718603428) (lf 828752501456273430) (lf 127558718603428) (lf 127558718603428)) (lf 3391821)) (node (node (lf 12819112095) (lf 8043600165833586163756) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 8855392030659290234956) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 828759099599880230) (lf 140203773452495) (lf 140203773452495)) (lf 3408249))) (node (node (node (lf 1368199) (lf 14227767307) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 1117009263874179124) (lf 3288703013) (lf 3288703013)) (node (lf 14295908500) (lf 6493992579054663139336) (lf 14295908500) (lf 14295908500)) (node (lf 17114783983) (lf 1044957173300052048) (lf 17114783983) (lf 17114783983))) (node (node (lf 5436088337) (lf 1035951068658057312) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 128655343566906) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699579599) (lf 693631313126834188) (lf 140202699579599) (lf 140202699579599)) (lf 3277089)) (node (node (lf 1515681) (lf 123151745187880) (lf 1515681) (lf 1515681)) (node (lf 55530505183301) (lf 131956428636256) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108013067185963174) (lf 828750302701420570) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3490135)) (node (node (lf 15100813469) (lf 139649520484396) (lf 15100813469) (lf 15100813469)) (node (lf 6376005711) (lf 9150611997831264501844) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 96761721258026) (lf 132507192074449) (lf 132507192074449)) (lf 9060024331)))) (node (node (node (node (lf 155659) (lf 9060286504) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 963870381587218484) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192781) (lf 9371999951612480929882) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 936845484885590064) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 16643981323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1117015860944044084) (lf 11879702695) (lf 11879702695)) (node (lf 2040023) (lf 1044931879700398088) (lf 2040023) (lf 2040023)) (lf 3227907)) (node (node (lf 14161191059) (lf 9371720694350722990108) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 15033172040) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101206689) (lf 828747003763834900) (lf 15101206689) (lf 15101206689)) (lf 3506485)) (node (node (lf 18143888236557) (lf 17046683688) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477224663142154308) (lf 1008918473160097864) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407411962059) (lf 792721500045443104) (lf 131407411962059) (lf 131407411962059)) (lf 3506533))) (node (node (node (lf 1335435) (lf 94567060275244) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 15301640244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080978823360118928) (lf 630578719320277000) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130791) (lf 15570763846) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 139646433034247) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 112162400469046) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060489244874) (lf 909801896486158344) (lf 122060489244874) (lf 122060489244874)) (lf 3195149)) (node (node (lf 10537312389) (lf 125354795368476) (lf 10537312389) (lf 10537312389)) (node (lf 11732412989545260630046) (lf 139651667968076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 1071957876316946452) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 2214846491) (lf 1144046255204073512) (lf 2214846491) (lf 2214846491)) (node (lf 129206375243971) (lf 1117015860944044104) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438291503) (lf 101166075953188) (lf 69826438291503) (lf 69826438291503)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 12482723847) (lf 11074084997) (lf 11074084997)) (node (lf 1333088032240467976) (lf 963882476215304244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430134467) (lf 675614715459846152) (lf 14430134467) (lf 14430134467)) (node (lf 16712130793) (lf 127557308121156) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695903) (lf 1053959967663112203) (lf 1695903) (lf 1695903)) (node (lf 837769598262853778) (lf 9150620988537844842550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364451359) (lf 6493920523659648335884) (lf 69825364451359) (lf 69825364451359)) (lf 3227927)) (node (node (lf 118209782210711) (lf 9371954881531346681884) (lf 118209782210711) (lf 118209782210711)) (node (lf 4765294659) (lf 136353804124246) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 101165136658454) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 14966579355) (lf 8412553061706957799468) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920104460) (lf 8855419052257054507084) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8855513644349823500462) (lf 909828290939273254) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506553))) (node (node (node (lf 9740061023700435124228) (lf 14362435670) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634421388) (lf 1026938369496236084) (lf 96768634421388) (lf 96768634421388)) (node (lf 65427317907527) (lf 747672309497905160) (lf 65427317907527) (lf 65427317907527)) (lf 17114718399)) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1144016568389795898) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161194654) (lf 828753600296828940) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227943)) (node (node (lf 50031738724379) (lf 139646432870440) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530236715013) (lf 128658162139236) (lf 55530236715013) (lf 55530236715013)) (node (lf 136904835916005) (lf 999883785980166170) (lf 136904835916005) (lf 136904835916005)) (lf 3473755)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8412697199984778100822) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 15570763818) (lf 132507191877809) (lf 132507191877809)) (lf 123154362793995)))) (node (node (node (node (lf 548883) (lf 123154362794024) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1116992771199516724) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192721) (lf 9150621011627589025888) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 936853188446388286) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 112155286896651) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1144039658134208564) (lf 16040452263) (lf 16040452263)) (node (lf 136354475983060) (lf 936849886690279432) (lf 136354475983060) (lf 136354475983060)) (lf 3449251)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (node (lf 12550815898) (lf 16107044936) (lf 12550815898) (lf 12550815898)) (node (lf 6913040483) (lf 747678906567671828) (lf 6913040483) (lf 6913040483)) (lf 3162431)) (node (node (lf 2214830101) (lf 1144026463994478632) (lf 2214830101) (lf 2214830101)) (node (lf 1663051) (lf 1008922871206674504) (lf 1663051) (lf 1663051)) (node (lf 15772434634) (lf 936849888300892192) (lf 15772434634) (lf 15772434634)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 16643981364) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 999913478834339920) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187979) (lf 1008918475777507404) (lf 1187979) (lf 1187979)) (node (lf 131953275011216) (lf 123157516910646) (lf 131953275011216) (lf 131953275011216)) (node (lf 999919527894007962) (lf 7674755336560062316552) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309487) (lf 125358553464916) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 909808493555925012) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 2080595991) (lf 981879282806980652) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 1080990361923141704) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 101166076166180) (lf 132507192090855) (lf 132507192090855)) (lf 3506545))) (node (node (node (lf 738671712145571973) (lf 918836587893719098) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90068884478223274941366282) (lf 1080976068271767604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 693629113969360904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039993) (lf 127556905418822) (lf 2039993) (lf 2039993))) (node (node (lf 1140957193) (lf 1144031961552699403) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 12482838586) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 666609715362562060) (lf 123710025195735) (lf 123710025195735)) (lf 3162395)) (node (node (lf 1319063) (lf 94562832187432) (lf 1319063) (lf 1319063)) (node (lf 6644359235) (lf 126458467762266) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 1071957876451164182) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (node (lf 13960323274) (lf 9371972922318135263308) (lf 13960323274) (lf 13960323274)) (node (lf 1974385) (lf 1071957877524906022) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 15033491552) (lf 79174032212100) (lf 79174032212100)) (node (lf 96768634421388) (lf 1144031961552699444) (lf 96768634421388) (lf 96768634421388)) (node (lf 12618104422856248672278) (lf 8191102041038283653128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140203773386943)) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 8412679170193105797178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 102815008792731) (lf 1053944574500093992) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115941660810297348) (lf 128658296356966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093924) (lf 127555698114586) (lf 136355080093924) (lf 136355080093924)) (lf 3318163)) (node (node (lf 6644097059) (lf 8265123224305089069100) (lf 6644097059) (lf 6644097059)) (node (lf 14027448523) (lf 8855446079352376918102) (lf 14027448523) (lf 14027448523)) (node (lf 16174948529) (lf 15569829930) (lf 16174948529) (lf 16174948529)) (lf 10469212167)))) (node (node (node (node (lf 1138821) (lf 128652189450280) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1053944574500094004) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298454544) (lf 9372063005305799114848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 12348604484) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 123151745351687) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688745) (lf 1144040757645852724) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275482) (lf 855758700554993672) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3383707)) (node (node (lf 46732801122323) (lf 7896044218846057807900) (lf 46732801122323) (lf 46732801122323)) (node (lf 483357) (lf 117661435084876) (lf 483357) (lf 483357)) (node (lf 6913024035) (lf 792714902841458708) (lf 6913024035) (lf 6913024035)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1026943867054456872) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1008923970718318664) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 87965628399648) (lf 69826572574827) (lf 69826572574827)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 12214255623) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 117653516124212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151171) (lf 828743704423596040) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 1071978769453793374) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 963886874261880843) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 131953610063926) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034719) (lf 1044957168468213768) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 10256632915856606773254) (lf 8855392004271011168284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551866527) (lf 136353669906516) (lf 140200551866527) (lf 140200551866527)) (node (lf 1603336999258325028) (lf 1071938082557181972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244363)) (node (node (lf 6375596055) (lf 1080958476085526572) (lf 6375596055) (lf 6375596055)) (node (lf 8634058123378647646346) (lf 1117024657037197384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 90164651655204) (lf 131407411994831) (lf 131407411994831)) (lf 3473779))) (node (node (node (lf 319495) (lf 589835) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 981901273039798324) (lf 3288703019) (lf 3288703019)) (node (lf 186922681647124) (lf 720650711867850760) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640414) (lf 127558247759942) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731785) (lf 1053962166686400523) (lf 2214731785) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 119859250413626) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245099727) (lf 1044916486805815308) (lf 122610245099727) (lf 122610245099727)) (lf 3293467)) (node (node (lf 1319061) (lf 1144008871808172072) (lf 1319061) (lf 1319061)) (node (lf 124258908455107) (lf 139652607492186) (lf 124258908455107) (lf 124258908455107)) (node (lf 135805324288167) (lf 936831191234428950) (lf 135805324288167) (lf 135805324288167)) (lf 3473749)) (node (node (lf 1297089471455674384) (lf 126455380754476) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13960323212) (lf 9372026965513663807564) (lf 13960323212) (lf 13960323212)) (node (lf 1657386792661942320) (lf 936839987327451174) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3441023))) (node (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1053962166686400564) (lf 4228259887) (lf 4228259887)) (node (lf 14967038103) (lf 74771488653320) (lf 14967038103) (lf 14967038103)) (lf 2089185)) (node (node (lf 7674638256168252833928) (lf 85765396955164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 9371927876426256826426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556703776) (lf 909828289194442764) (lf 193520556703776) (lf 193520556703776)) (lf 3309867)) (node (node (lf 120409073885339) (lf 14362001448) (lf 120409073885339) (lf 120409073885339)) (node (lf 98530627489893313900199942) (lf 131957099724906) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801099) (lf 828752502127362080) (lf 61030076801099) (lf 61030076801099)) (lf 3440993)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 9371999949413457674326) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 101166881472560) (lf 974899) (lf 974899)) (lf 954848891969896476))))) (node (node (node (node (node (lf 155653) (lf 9328558120) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 9150638997438796218412) (lf 55528357404707) (lf 55528357404707)) (node (lf 62127843434569) (lf 9150593986731289870426) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 96761721421872) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 15704612970) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1035951066443415604) (lf 4228243495) (lf 4228243495)) (node (lf 1761493) (lf 792708305905909768) (lf 1761493) (lf 1761493)) (lf 3162371)) (node (node (lf 5570224147) (lf 1053928081825529884) (lf 5570224147) (lf 5570224147)) (node (lf 4228341803) (lf 14227767368) (lf 4228341803) (lf 4228341803)) (node (lf 123710025113761) (lf 936825693676290060) (lf 123710025113761) (lf 123710025113761)) (lf 3391797)) (node (node (lf 8043618172539877081226) (lf 15704342568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 40136939708425) (lf 139654620758136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 87965628186656) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391845))) (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 14362001460) (lf 56628003282983) (lf 56628003282983)) (node (lf 132505178579089) (lf 6493884492663606050824) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 130854232637508) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 128649974579211) (lf 253969) (lf 253969)) (node (lf 11216124826914795094032) (lf 1144050653250650164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245066907) (lf 999873890375729160) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 10537312403) (lf 117658213859356) (lf 10537312403) (lf 10537312403)) (node (lf 69823216705591) (lf 128656551526476) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 936849887495585812) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 86321998758028) (lf 1144040757645852712) (lf 86321998758028) (lf 86321998758028)) (node (lf 120410416455883) (lf 1117012562409111624) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574799) (lf 936836688792567840) (lf 69826572574799) (lf 69826572574799)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 1008906381149601846) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 136347495497780) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1044916486537379848) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 15569829956) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701855) (lf 6051198665889813790732) (lf 69825498701855) (lf 69825498701855)) (lf 3227925)) (node (node (lf 12282224791) (lf 9371927859933582409756) (lf 12282224791) (lf 12282224791)) (node (lf 1144019320927797406) (lf 126458199326806) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369781412) (lf 828753600967917590) (lf 15369781412) (lf 15369781412)) (lf 3440973)) (node (node (lf 14966595743) (lf 8264961094718503436332) (lf 14966595743) (lf 14966595743)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 855785095410728998) (lf 140203773452463) (lf 140203773452463)) (lf 3424633))) (node (node (node (lf 1122313) (lf 14228217940) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1144030862041055284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 828752500516749320) (lf 1761367) (lf 1761367)) (node (lf 17114783967) (lf 8781650092559614853200) (lf 17114783967) (lf 17114783967))) (node (node (lf 5436219409) (lf 1053965465221333003) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699579551) (lf 828750301761896460) (lf 140202699579551) (lf 140202699579551)) (lf 3326241)) (node (node (lf 1515657) (lf 126450682724392) (lf 1515657) (lf 1515657)) (node (lf 42336097181701) (lf 136354475212896) (lf 42336097181701) (lf 42336097181701)) (node (lf 1108016365787996326) (lf 720660607472500762) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3359067)) (node (node (lf 123705863938193) (lf 981879282807144492) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 12348588074) (lf 132507192074417) (lf 132507192074417)) (lf 100064618266635)))) (node (node (node (node (lf 286731) (lf 112155286634503) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 981884780365135924) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395921) (lf 9372026973210245202010) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859763) (lf 127555160555568) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 16644137080) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 1144037459110920244) (lf 12819243183) (lf 12819243183)) (node (lf 1843413) (lf 855785093397463048) (lf 1843413) (lf 1843413)) (lf 3318163)) (node (node (lf 10403111059) (lf 10469408796) (lf 10403111059) (lf 10403111059)) (node (lf 12752216242) (lf 15301640264) (lf 12752216242) (lf 12752216242)) (node (lf 1843361) (lf 828750302298767380) (lf 1843361) (lf 1843361)) (lf 3522869)) (node (node (lf 2214830107) (lf 981896874993221672) (lf 2214830107) (lf 2214830107)) (node (lf 1477220814650114056) (lf 1053954470104891464) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130857656139978) (lf 855785095008075808) (lf 130857656139978) (lf 130857656139978)) (lf 3359079))) (node (node (node (lf 1335443) (lf 102263909990452) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 15435874356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8855446076609906966672) (lf 8190984947447971807240) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130775) (lf 130854232637510) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 139647037456456) (lf 647199) (lf 647199)) (node (lf 131953275027628) (lf 116560447045686) (lf 131953275027628) (lf 131953275027628)) (node (lf 122060489244826) (lf 936823494653034504) (lf 122060489244826) (lf 122060489244826)) (lf 3244301)) (node (node (lf 14295474325) (lf 126454307012636) (lf 14295474325) (lf 14295474325)) (node (lf 11732696719070832476190) (lf 117661971955796) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 81368558632980) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 2214846487) (lf 819749693805723692) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 1144037459110920264) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 828759099465662500) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 12482723851) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732491784) (lf 981896874993221684) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430134419) (lf 675614715594063880) (lf 14430134419) (lf 14430134419)) (node (lf 16712130745) (lf 1071971067906097220) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695919) (lf 1080981567373705302) (lf 1695919) (lf 1695919)) (node (lf 3557187621) (lf 9371981917422762115126) (lf 3557187621) (lf 3557187621)) (node (lf 69825364418591) (lf 828743704692031500) (lf 69825364418591) (lf 69825364418591)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 8855464061865049227292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 139652339056726) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 936849887629803542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211601)) (node (node (lf 12819095703) (lf 11543314476) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 9150566957436944203852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762365821102) (lf 936849888703545382) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 14630469639) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11812577444) (lf 1053959967663112244) (lf 11812577444) (lf 11812577444)) (node (lf 52232641372183) (lf 747672309632122888) (lf 52232641372183) (lf 52232641372183)) (lf 17114587327)) (node (node (lf 14026940557) (lf 1144037459715145824) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 9371864826031473524794) (lf 105015642841255) (lf 105015642841255)) (node (lf 9371954918371161129118) (lf 101164465340428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 12214255656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 101165405077530) (lf 136905372803303) (lf 136905372803303)) (lf 3490139)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 8855419057754612645974) (lf 6375989319) (lf 6375989319)) (node (lf 16175145169) (lf 130854232637482) (lf 16175145169) (lf 16175145169)) (lf 131950455947275)))) (node (node (node (node (lf 548899) (lf 125353386082344) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1144014369366392884) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553310987325458780586000) (lf 9371999954911015813216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 999903583229689918) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 116557292929096) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1053968763756265524) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 999900281473581064) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 14161240211) (lf 8264961085922410414108) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 16643981384) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 747678906701889556) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 2214830093) (lf 981901273039798312) (lf 2214830093) (lf 2214830093)) (node (lf 58829979623499) (lf 1080980466318344264) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 127555698163744) (lf 130857656139978) (lf 130857656139978)) (lf 3359083))) (node (node (node (lf 1089541) (lf 1138740) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 17046683700) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 127557308973136) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 1008918473160097803) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1044946173351772168) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 126458065109076) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 936830091722801172) (lf 55531981545509) (lf 55531981545509)) (lf 3490121)) (node (node (lf 4228112411) (lf 1008900880973856812) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 1144040757645852744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090831) (lf 101166076182564) (lf 132507192090831) (lf 132507192090831)) (lf 3359091))) (node (node (node (lf 1105927) (lf 1080966174479351866) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1117004865827602484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 693629114103578632) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 1071967769371164742) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214731789) (lf 1008926172358901850) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 112162668904506) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (lf 3195163)) (node (node (lf 1237129) (lf 954857684640038952) (lf 1237129) (lf 1237129)) (node (lf 97322144410151951708749891) (lf 128657491050586) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643239) (lf 82468070260758) (lf 128108608643239) (lf 128108608643239)) (lf 3375445)) (node (node (lf 1297054836638056464) (lf 119858310889516) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 114362968260748) (lf 8855473095452583051340) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856716849) (lf 91264163282982) (lf 62129856716849) (lf 62129856716849)) (lf 3359103))) (node (node (node (lf 1138699) (lf 15033171979) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1008926169741606964) (lf 1433647) (lf 1433647)) (node (lf 14967038163) (lf 1044926382142177288) (lf 14967038163) (lf 14967038163)) (lf 1148553160883421374)) (node (node (lf 11879587985) (lf 1080992560946429963) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 8634040099078023069754) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 792710504929165324) (lf 53332689952801) (lf 53332689952801)) (lf 3162411)) (node (node (lf 120407194837147) (lf 589864) (lf 120407194837147) (lf 120407194837147)) (node (lf 47833655337027) (lf 131956831289446) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355549880550) (lf 1071957876719599642) (lf 136355549880550) (lf 136355549880550)) (lf 3342687)) (node (node (lf 11208532131) (lf 8634058105779951190060) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 9150593984532266614870) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367650955440) (lf 130849266253866) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 136348502523944) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1144016568389681204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085573325) (lf 9372026978707803340900) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 111063023042628) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552966797) (lf 123154362794056) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 1080992560946430004) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224209946) (lf 855758700689211400) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178761)) (node (node (lf 46732801187861) (lf 8633913981795782049820) (lf 46732801187861) (lf 46732801187861)) (node (lf 434221) (lf 119860458373196) (lf 434221) (lf 434221)) (node (lf 7181459523) (lf 792714902975676436) (lf 7181459523) (lf 7181459523)) (lf 3547567)) (node (node (lf 88521223348365) (lf 1117015860944044072) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 1117010363385823304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 936836688792551456) (lf 62129856929871) (lf 62129856929871)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 119852807815220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151123) (lf 666607516205088776) (lf 5839151123) (lf 5839151123)) (node (lf 9372063017957162926262) (lf 130857454469230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302667) (lf 981901273039798283) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (node (lf 53332690001999) (lf 1071984263790706696) (lf 53332690001999) (lf 53332690001999)) (lf 3293455)) (node (node (lf 10256777031044682629126) (lf 8043744272225569259548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 860289795624386718) (lf 139652204838996) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 195719848296484) (lf 8191291198819703324692) (lf 195719848296484) (lf 195719848296484)) (lf 3293515)) (node (node (lf 6375858207) (lf 1144008871808237612) (lf 6375858207) (lf 6375858207)) (node (lf 8634058124478159274122) (lf 1144046255204073544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 936838887815823396) (lf 131407411994799) (lf 131407411994799)) (lf 3506547))) (node (node (node (lf 581639) (lf 13690830855) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1008922871206674484) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 7453205256490795139080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 1071978764487606342) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 1080983764853276683) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 123157785346106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612375) (lf 8781316788803793485836) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 1220745) (lf 426024) (lf 1220745) (lf 1220745)) (node (lf 46734143692867) (lf 125359358771296) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365787996386) (lf 999881586957139990) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3490133)) (node (node (lf 10805829789) (lf 128654404042796) (lf 10805829789) (lf 10805829789)) (node (lf 1695823) (lf 9372062994310682837068) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 127554489466918) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3473791))) (node (node (node (lf 614411) (lf 15436144742) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1080983764853276724) (lf 7449485359) (lf 7449485359)) (node (lf 16577650839) (lf 909801896485928968) (lf 16577650839) (lf 16577650839)) (lf 2040049)) (node (node (lf 1204243) (lf 10469310492) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9371972912422530613306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321425) (lf 936849886958714892) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 120409073901723) (lf 14630469672) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217785703672605851654) (lf 136355146301546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 828753601639006240) (lf 61030076801067) (lf 61030076801067)) (lf 3473761)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 9372026971011221946454) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 101166881488944) (lf 811091) (lf 811091)) (lf 963856091224653852))))) (node (node (node (node (node (lf 286725) (lf 327687) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 9371999926323713490988) (lf 55528894275619) (lf 55528894275619)) (node (lf 53331750395977) (lf 9371972930014716657754) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 936845484885573680) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 16107233392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1053965465221333044) (lf 7449468967) (lf 7449468967)) (node (lf 16711950551) (lf 7453277314084833198088) (lf 16711950551) (lf 16711950551)) (lf 3187075)) (node (node (lf 10403094675) (lf 1144000075715117084) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 14362001480) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321377) (lf 127552744636428) (lf 15101321377) (lf 15101321377)) (lf 3424565)) (node (node (lf 1286173) (lf 16107044904) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 954875276826345544) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 828759099197227040) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424613))) (node (node (node (lf 1597575) (lf 11543085067) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 14630469684) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069898670284) (lf 828739306377019400) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7986667575) (lf 114361557975110) (lf 7986667575) (lf 7986667575))) (node (node (lf 385041) (lf 128652189450312) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 102266795671606) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245001371) (lf 127552476184584) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 14295408787) (lf 119857237147676) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 131955086458956) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 999900282278887444) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 87971467526284) (lf 1080992560946429992) (lf 87971467526284) (lf 87971467526284)) (node (lf 129206509478091) (lf 1144034160575987784) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 127554086813728) (lf 69826438324327) (lf 69826438324327)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1035927978913873974) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 139646433034292) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 8781316786604770230280) (lf 14295916691) (lf 14295916691)) (node (lf 3080313) (lf 936859778536783940) (lf 3080313) (lf 3080313))) (node (node (lf 1695879) (lf 1008923970718318603) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 6124985642184786214924) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)) (node (node (lf 14429905047) (lf 8486511165991677591580) (lf 14429905047) (lf 14429905047)) (node (lf 9371806279240076607646) (lf 128657222615126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15571132580) (lf 828759098526138390) (lf 15571132580) (lf 15571132580)) (lf 3457357)) (node (node (lf 10671579287) (lf 8633895976193365557292) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 8412679180088710447180) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762366017742) (lf 101166210383910) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288702989) (lf 981902372551442484) (lf 3288702989) (lf 3288702989)) (node (lf 52232641470535) (lf 6494001586253917896712) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783935) (lf 1071984268622544976) (lf 17114783935) (lf 17114783935))) (node (node (lf 9731940489) (lf 1080987064931844192) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 136351925076026) (lf 105015777091751) (lf 105015777091751)) (node (lf 9371954918371161194702) (lf 720652910891106316) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162407)) (node (node (lf 828750302433935496) (lf 128649974415400) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 55531042054213) (lf 139653010145376) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 828753601236353050) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391835)) (node (node (lf 1008894837821505680) (lf 1008900880974020652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 9372026969911710318676) (lf 5302214727) (lf 5302214727)) (node (lf 16175194321) (lf 12348604458) (lf 16175194321) (lf 16175194321)) (lf 1105931)))) (node (node (node (node (lf 548875) (lf 116557292929064) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1008906378532012084) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192777) (lf 9372063002007264231514) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 104465953226814) (lf 1728691) (lf 1728691))) (node (node (lf 112709673787525) (lf 17046757502) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 1080989262411497524) (lf 16040468655) (lf 16040468655)) (node (lf 2040021) (lf 101164197117960) (lf 2040021) (lf 2040021)) (lf 3326211)) (node (node (lf 12013723795) (lf 1053928081825628188) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 15435874376) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101206689) (lf 828752501322055700) (lf 15101206689) (lf 15101206689)) (lf 3359031)) (node (node (lf 15944730714125) (lf 1053954470104891432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142154248) (lf 1117004865827602504) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15973834978) (lf 101165807730720) (lf 15973834978) (lf 15973834978)) (lf 3408231))) (node (node (node (lf 1597587) (lf 425991) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 15704342580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898670224) (lf 1044912088490803208) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 936859785516154954) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 139646433034251) (lf 647215) (lf 647215)) (node (lf 1080961229026328720) (lf 117659958689846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060489179290) (lf 999873890375745544) (lf 122060489179290) (lf 122060489179290)) (lf 3260685)) (node (node (lf 14295408773) (lf 128653330300956) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719070564040734) (lf 119860995244116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442819) (lf 936830091722784788) (lf 15772442819) (lf 15772442819)) (lf 3342663)) (node (node (lf 4228128799) (lf 11543150636) (lf 4228128799) (lf 4228128799)) (node (lf 120410416439491) (lf 1117018059967332424) (lf 120410416439491) (lf 120410416439491)) (node (lf 110621361578709332299202606) (lf 792723699068698660) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 102263641669690) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1008918473160097844) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 7674521149379438624776) (lf 14698569923) (lf 14698569923)) (node (lf 2040041) (lf 936859778536783942) (lf 2040041) (lf 2040041))) (node (node (lf 7600842271574581133446) (lf 1117010364392734806) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 9150666024534118629430) (lf 3557072917) (lf 3557072917)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463)) (node (node (lf 1237141) (lf 9371972895929856196636) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 999900282413105174) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244369)) (node (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920055308) (lf 9150593979034708475980) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762097385646) (lf 999900283486847014) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 14630469643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11812577420) (lf 1080981565829988404) (lf 11812577420) (lf 11812577420)) (node (lf 65427317907479) (lf 7453232278088559411208) (lf 65427317907479) (lf 65427317907479)) (lf 140204310388959)) (node (node (lf 10805715081) (lf 1144037459110920203) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 8634031091878768312378) (lf 105015642841239) (lf 105015642841239)) (node (lf 9371954918370892693662) (lf 76970511908876) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 12482723880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803301) (lf 936849887898239002) (lf 136905372803301) (lf 136905372803301)) (lf 3162463)) (node (node (lf 2886000675) (lf 8855355984270085161004) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 9150566962934502342742) (lf 7449731143) (lf 7449731143)) (node (lf 16175145137) (lf 111055641034794) (lf 16175145137) (lf 16175145137)) (lf 85764591550471)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 12482723892) (lf 94569074278532) (lf 94569074278532)) (node (lf 101553901283135817486237712) (lf 9150666047623862812768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 127556101013566) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 117656804573256) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731410598) (lf 1080990361923141684) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232909840411) (lf 127555697967112) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483381) (lf 17046683720) (lf 483381) (lf 483381)) (node (lf 6778806339) (lf 8781397857995132813332) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 1946329101) (lf 1053958868151468072) (lf 1946329101) (lf 1946329101)) (node (lf 58829174300739) (lf 1117009263874179144) (lf 58829174300739) (lf 58829174300739)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999)) (lf 3391851))) (node (node (node (lf 872488965) (lf 9060286516) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 112155286896692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 6124985639985762959368) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 1071971072872398928) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 1053954470104891403) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 8191291192222633558024) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 47830836371475) (lf 1035913683047874588) (lf 47830836371475) (lf 47830836371475)) (node (lf 140200551866551) (lf 128657088397396) (lf 140200551866551) (lf 140200551866551)) (node (lf 195719848542276) (lf 999880487445512212) (lf 195719848542276) (lf 195719848542276)) (lf 3162443)) (node (node (lf 6375596059) (lf 1026915279751774252) (lf 6375596059) (lf 6375596059)) (node (lf 8634004080183119200394) (lf 1080992560946430024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 127555698196516) (lf 132507192090799) (lf 132507192090799)) (lf 3391859))) (node (node (node (lf 73735) (lf 589831) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1144026463994478644) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 828750301493461000) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 999913472794427462) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 7674512144379207122956) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 1515671) (lf 1008900880973791272) (lf 1515671) (lf 1515671)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 936831191234412566) (lf 135805726957799) (lf 135805726957799)) (lf 3391829)) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114362968260748) (lf 8855491109851092566092) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723713616) (lf 936839987327434790) (lf 202317723713616) (lf 202317723713616)) (lf 3383707))) (node (node (node (lf 106507) (lf 15301640199) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1026940568519524404) (lf 3288719403) (lf 3288719403)) (node (lf 14430134423) (lf 8781397851398063046664) (lf 14430134423) (lf 14430134423)) (lf 2089209)) (node (node (lf 14027071633) (lf 1144046255204073483) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 8855401027962940342330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818512) (lf 101164465553420) (lf 193520556818512) (lf 193520556818512)) (lf 3195179)) (node (node (lf 102814874558611) (lf 13690830888) (lf 102814874558611) (lf 102814874558611)) (node (lf 47834058006599) (lf 136354877866086) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880548) (lf 84667093516314) (lf 136355549880548) (lf 136355549880548)) (lf 3375457)) (node (node (lf 12013838499) (lf 8855419034664868462636) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 8634103164865969160278) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 999910174259494954) (lf 974947) (lf 974947)) (lf 10469212171)))) (node (node (node (node (lf 1335429) (lf 139646432772103) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 589876) (lf 125355869642884) (lf 125355869642884)) (node (lf 132505178595533) (lf 9372063010803357253738) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800663) (lf 114361557975108) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 123151745351691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695639569) (lf 1117021358502264884) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558295504352788506) (lf 74771488866312) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211529)) (node (node (lf 46732801122309) (lf 10469572636) (lf 46732801122309) (lf 46732801122309)) (node (lf 434205) (lf 123158993305676) (lf 434205) (lf 434205)) (node (lf 7181459491) (lf 855785094202769428) (lf 7181459491) (lf 7181459491)) (lf 3457347)) (node (node (lf 720662262378037388) (lf 1144039658134208552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291179273090748661770) (lf 1144031961552699464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 999887084515262496) (lf 62129856929839) (lf 62129856929839)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 100064618414134) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 123151745351732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586579) (lf 666607516339306504) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 104458302816318) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (lf 3326223)) (node (node (lf 10256777044239291965446) (lf 8265105201110486532124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1144019321196298414) (lf 119861129461846) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108474425509) (lf 720658408449245206) (lf 128108474425509) (lf 128108474425509)) (lf 3342667)) (node (node (lf 10805829787) (lf 100067101294636) (lf 10805829787) (lf 10805829787)) (node (lf 1679437) (lf 1144050653250650184) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 1044957170347261988) (lf 140203773485263) (lf 140203773485263)) (lf 3252619))) (node (node (node (lf 1122439) (lf 13690830859) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 1053958868151468084) (lf 3020251173) (lf 3020251173)) (node (lf 186922681532436) (lf 7674566185375712411656) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563509310) (lf 130857453862982) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957257) (lf 1144034160575987723) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 125356808634426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245099679) (lf 693631311247785996) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 1515669) (lf 112155286732840) (lf 1515669) (lf 1515669)) (node (lf 55530236715075) (lf 126458870415456) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394278) (lf 127553415725078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)) (node (node (lf 123705863954589) (lf 131952938975276) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 1044957170481479718) (lf 202317723467824) (lf 202317723467824)) (lf 3506559))) (node (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1117012562409111604) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 936823494652805128) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2040033)) (node (node (lf 1543675923) (lf 918820090991149084) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 127555697999884) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 120409073868947) (lf 15033172008) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217821735768226848774) (lf 139653681234026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 747685503637438496) (lf 61030076604459) (lf 61030076604459)) (lf 3490145)) (node (node (lf 1017911383462019235) (lf 9150593961442522431532) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1071978771065200842) (lf 9372062999808240975958) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 811059) (lf 936849889374634032) (lf 811059) (lf 811059)) (lf 1008892087498440732))))) (node (node (node (node (node (lf 548869) (lf 327691) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 12214255668) (lf 29140078370853) (lf 29140078370853)) (node (lf 62127843418185) (lf 9150621008329054142554) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 127555160539184) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 16107044875) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 1080987063388209204) (lf 7449600047) (lf 7449600047)) (node (lf 1843415) (lf 7674638242969750470664) (lf 1843415) (lf 1843415)) (lf 3195139)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 14630469704) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843409) (lf 1044957168736649228) (lf 1843409) (lf 1843409)) (lf 3473717)) (node (node (lf 18143888236565) (lf 16643981352) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 792721499911225376) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 15033172020) (lf 30239724199971) (lf 30239724199971)) (node (lf 1008921229322190992) (lf 630578719186059272) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114800375) (lf 122058139484230) (lf 17114800375) (lf 17114800375))) (node (node (lf 647185) (lf 136348502523976) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 12214403126) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410684874907) (lf 1071931485487398920) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216672799) (lf 136353133035596) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772475619) (lf 127555698065428) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 1302559) (lf 1144042956669141032) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 1035951066443415624) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 828753601907441700) (lf 69826438291535) (lf 69826438291535)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 1144014369970962486) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508196) (lf 954875276826345524) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698602707) (lf 828744803935240200) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 999913472794427460) (lf 2040055) (lf 2040055))) (node (node (lf 1433759) (lf 1035945571099918422) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 9371972910223507357750) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 666609713483513868) (lf 69825364451407) (lf 69825364451407)) (lf 3211543)) (node (node (lf 118209782145171) (lf 8855446047466539712540) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 101165136642070) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 12819095707) (lf 102266124582956) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104516) (lf 9150548943038434689100) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372026984762366017710) (lf 101166210400294) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 14362001419) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 1008923970718318644) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 828753600028393480) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114718431) (lf 1071984269562069086) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805715085) (lf 1080987063388209163) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 139650460008506) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265145767599913156766) (lf 828752500785184780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211559)) (node (node (lf 1269787) (lf 131948911951912) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 126459138850916) (lf 46734143692805) (lf 46734143692805)) (node (lf 132506789404901) (lf 936833390257455130) (lf 132506789404901) (lf 132506789404901)) (lf 3440987)) (node (node (lf 1335331) (lf 1116987273641525292) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 122058139484202) (lf 16175194289) (lf 16175194289)) (lf 117656804573195)))) (node (node (node (node (lf 286739) (lf 117656804573224) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 1053942375476805684) (lf 55528357404677) (lf 55528357404677)) (node (lf 53331750363153) (lf 9371972933313251541088) (lf 53331750363153) (lf 53331750363153)) (node (lf 135255098540210) (lf 104465953243198) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 95118293082253) (lf 17046683659) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1117018059967332404) (lf 12819226791) (lf 12819226791)) (node (lf 2040033) (lf 101164197134344) (lf 2040033) (lf 2040033)) (lf 3350935)) (node (node (lf 14161207443) (lf 1144000075715215388) (lf 14161207443) (lf 14161207443)) (node (lf 12752216218) (lf 15704342600) (lf 12752216218) (lf 12752216218)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 18143888187405) (lf 1117004865827602472) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477224663142137864) (lf 1144026463994478664) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15973834954) (lf 101165807747104) (lf 15973834954) (lf 15973834954)) (lf 3424615))) (node (node (node (lf 1597603) (lf 1105972) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 16107044916) (lf 100617059360931) (lf 100617059360931)) (node (lf 1080987069898653840) (lf 8781280757807751200776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783975) (lf 127556906319946) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 981896874993221643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 119858981978166) (lf 131953275027600) (lf 131953275027600)) (node (lf 120410617757850) (lf 127552476200968) (lf 120410617757850) (lf 120410617757850)) (lf 3293453)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251522628260181950494) (lf 123159530176596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442787) (lf 127553281490964) (lf 15772442787) (lf 15772442787)) (lf 3408201)) (node (node (lf 6375612447) (lf 963864884029063212) (lf 6375612447) (lf 6375612447)) (node (lf 129207314800843) (lf 1053968763756265544) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361574202983892762670) (lf 1044931881579446308) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 102263910105146) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1053954470104891444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1044917586049024008) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 999910174259494982) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 1144031962157006934) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 9372062982216054931510) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 666609715228344332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326231)) (node (node (lf 10805764233) (lf 11543085096) (lf 10805764233) (lf 10805764233)) (node (lf 5570617411) (lf 125358956118106) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012120989734) (lf 127555698081814) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3260753)) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372022478413690945710) (lf 127555698212902) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 14630871130) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611177100) (lf 1117010363385823284) (lf 11611177100) (lf 11611177100)) (node (lf 12618104422856248672326) (lf 7674593206973476683784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310388927)) (node (node (lf 11879456905) (lf 1080989262411497483) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 9371900854828492554298) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371950412022486253726) (lf 909804095509184524) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 963872580610506792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 139653278580836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465828) (lf 999900282681540634) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277151)) (node (node (lf 3422871587) (lf 9150503889449974857772) (lf 3422871587) (lf 3422871587)) (node (lf 7449862223) (lf 8412724221582542372950) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 114354578571306) (lf 132506789224625) (lf 132506789224625)) (lf 837755301926486044)))) (node (node (node (node (lf 1106053) (lf 128649974317063) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1026922976333217844) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553901350691461298487312) (lf 9372026976508780085344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 1071961177267748926) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479093893) (lf 119855827861576) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1117019159478976564) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 1071957875511640072) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3547567)) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 483373) (lf 116561923440716) (lf 483373) (lf 483373)) (node (lf 7181492323) (lf 828759098391920660) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 88521223397517) (lf 1053959967663112232) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979639883) (lf 981902372551442504) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 855771894694527008) (lf 62129856929895) (lf 62129856929895)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 139646432870411) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 116553870278708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 6493920521460625080328) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 127558248497246) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 1144026463994478603) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 128655075131446) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701915) (lf 1044949471886704648) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 47832447049751) (lf 1053928081825792028) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200551866543) (lf 131955623329876) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542244) (lf 127553281507348) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 4228112407) (lf 1053936877918650412) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478226456714) (lf 1144042956669141064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485287) (lf 1071957877390688292) (lf 140203773485287) (lf 140203773485287)) (lf 3424627))) (node (node (node (lf 188423) (lf 1105992) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 963886874261880884) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681647172) (lf 720650711733633032) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 127557308121158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 117660227125306) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025162911) (lf 8191020978444014092300) (lf 123710025162911) (lf 123710025162911)) (lf 3277083)) (node (node (lf 10805747849) (lf 1080958476085461032) (lf 10805747849) (lf 10805747849)) (node (lf 15235375299) (lf 136354072559706) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 127553415708694) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 10625756950164884652048) (lf 125355869110316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758972044) (lf 9150666036628746534988) (lf 13758972044) (lf 13758972044)) (node (lf 202317723713584) (lf 127554489450534) (lf 202317723713584) (lf 202317723713584)) (lf 3408255))) (node (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1035947767908483124) (lf 3288719399) (lf 3288719399)) (node (lf 16577716439) (lf 74771354435592) (lf 16577716439) (lf 16577716439)) (lf 2089201)) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 8855419042361449857082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 101164465569804) (lf 193520556818464) (lf 193520556818464)) (lf 3244331)) (node (node (lf 120407060603027) (lf 14227767336) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 139653412798566) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 936833390257684506) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 9371972927815693402198) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 127558247759914) (lf 974931) (lf 974931)) (lf 918820095219302428)))) (node (node (node (node (lf 1597573) (lf 139647037456424) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 132506252353741) (lf 5460866824533992112136) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800631) (lf 122058139484228) (lf 8523800631) (lf 8523800631))) (node (node (lf 7526974222789667537028) (lf 126452897726536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 1144042956669141044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765570287405265141786) (lf 909801896486141960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227913)) (node (node (lf 10182836931262867980292) (lf 112160655638556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 368669) (lf 125358016593996) (lf 368669) (lf 368669)) (node (lf 15504023779) (lf 101165002424340) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 87971467575444) (lf 1053968763756265512) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291233317385788735498) (lf 1008926169741606984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 127554086797344) (lf 69826572574823) (lf 69826572574823)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 954863185621057590) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 126450682888244) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 7674512142180183867400) (lf 14430150867) (lf 14430150867)) (node (lf 25233924214) (lf 936853181466984510) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 1080980466318344203) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 9150503894947532996662) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001951) (lf 5682263784414951669772) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)) (node (node (lf 84023517546408279781031942) (lf 9371909845535072895004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019321196298398) (lf 123159664394326) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15571132642) (lf 1044923084546768918) (lf 15571132642) (lf 15571132642)) (lf 3375437)) (node (node (lf 10805829783) (lf 819749695013699628) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 101166210170918) (lf 140203773485231) (lf 140203773485231)) (lf 3375481))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1080980466318344244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 1044923083607244808) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884026638398) (lf 1044957172897398858) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 126456320278586) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699612367) (lf 828747003226963980) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 1319049) (lf 119852807651368) (lf 1319049) (lf 1319049)) (node (lf 46734412161093) (lf 128657893703776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071984270166999206) (lf 720660605593452570) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424599)) (node (node (lf 10805813393) (lf 136350985551916) (lf 10805813393) (lf 10805813393)) (node (lf 5436465223) (lf 8634103163766457532500) (lf 5436465223) (lf 5436465223)) (node (lf 16175194345) (lf 101166881308714) (lf 16175194345) (lf 16175194345)) (lf 85770966892555))) (node (node (node (lf 1269899) (lf 15704342535) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1144034160575987764) (lf 4228243499) (lf 4228243499)) (node (lf 15101255893) (lf 828759097586614280) (lf 15101255893) (lf 15101255893)) (lf 1974497)) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 9372026955618059157562) (lf 16644513974) (lf 16644513974)) (node (lf 15101321377) (lf 1071957875780075532) (lf 15101321377) (lf 15101321377)) (lf 3309873)) (node (node (lf 6862900449933387776138) (lf 15301640232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768159698950) (lf 136355548954736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 747685503771656224) (lf 58830516477995) (lf 58830516477995)) (lf 3514795)) (node (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 8412724223781565628506) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 999900284157935664) (lf 679987) (lf 679987)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p31708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4e38e8352802b1a3400a46898d120052343c68700291a0e34180149e93036402a8f489f2b0c1c0d9827f06513b7e02c8ede9df3040402b8ef89f2306a47c84f2d80c23cb21d9c0810765028603e80a0846b018411a43b581020ed21dcc081077108f6030823c8473018411c423780c208da11dc0610475052e02f814a813f01f404f409d80fa0272738c07f1ce1060603f818082ff01fc0bf4071809201c27c9c0f11e193d267a480689f2301dc07f818702d53e3e29680309e2f036c78b4f8d84f2037c14f4e958a063a527c5c50908593e2678287129f0f13ac2768f85888e12ba38bc7710e2d1cf638c873c8da31f343684f8381fa04e27c0c07f03923d5a7bfc19103a93df61058e7c8d730c5c48a40af8d7202ba7a0c0591e813d5e07b86e587e60332364c6e501111ade02a80af00aa1adc3de86c91eae04e27bdc5d308293de603c8f189eef1c8c34d468b80aa01ec3458f629eeb1b4c392478d8f6a1e3279acf3503b13d661a68f589dbf09f476f4f038e4a1cde3e78736876f02041db49a9854e03324d2c0af1e0604ea1ddc081077526864d089a50b4a26a27b9c061051203327b8c38708253dae0d980771ed53dbe27884189edb0b543764f6b82020b5478c4f6981720aba7afcf5f07753d9e01a80888def1a7c37b4f6387ba01541a68f629ecb01547b1c38506f53d767ae80ae9ec31d2420a4f5f804a03327aec6b70d3e01b235ec6bd015d0cbe32b832e9eb7015409d4f598afa0e7a7abc2d104693a162798e849eab1a7c3a646b38d6602ba10ec21d04551ed63e887b50c013d4e2f782ae9ea30154120803900d11bf634f86fc9e9f036412182770dd93c3e27984189dd702d406386570b5a174415746ed80aa3c3c3b886ed0452003c0028eea9e1f015435186cd1e1d1c563d087149e9b09541544f41820206c403c830705aa05ac7a086d59e0a1b52779c015015e3bcc34346f98ee21be27a5c0cb08591c863de87208e5b1c6439646e58dca02ba35ac6b5015d3bd618380af1dea05aa742c0af08323a1435946c1806e015406c818700d61b0408f4f499e3a074a77dc1f31df53d1e0278f209e8b0154068808500d63d0e34f86aa9e83040409c424f860e093a79fc437096a126279ec4b5181d3b5e0308ed69e7710d422b4f3980f2093a795cf2b15c13cde18a8ae09e6b3c1436f4f338ea21c6435846af8df21dc43574f3181d2099c154491b862a246a797c613096e1c3a789c07d01d2099c7894f2d851208d2378c7af0de11a5634a875a9daf0a2476b4f2b862a28b2794c7d70ecb1f443b247c38f8a1f0a35dc6bb015d1d563e887549e4f187425e865c8fa71f543e98ec68d831b043e7869c9e4b0fd40664f2387f613aa790c1f304291bce3e686f29e3f07b42a4822c8dd31ef43744f1d8dbe1a7e3de869e9e37061c0e94f1780b2090c78b4f1980ae02bc781813e9e2f00dc03446a98f9e1aa2789c04d01391bd63e786f49dff016478946e58d661f34353468f808a011c0d1468b8e5a02bc34786bc8d0b1b9437686850d161a6c3958efe9e2b1adc0574eff9dfe01b2393c7bd0e4d3c4e0f6822a9e230d34235837e9e1f01a400181389e1b01247454f0b81023c261f880cc9e0f3c0c0574f019e0202ba782c7bd0d913c0e36487bd0d6d3c0635c8ea102711bfe34586fe9dff001c1bd46c58f9a1b1277ec0570072036476dc069015e3b6c34d4efb851e018417282348daf1e8436b4ef9836204e277bc7cd0dc91b4e3e786d28e471f343914ef58da63bce3e786b49de31b6c0ea4eef81be3bb60e980af1db61b6a375c0b505511b2e36587a10dd53bae09c80691dd31b143e6869a9dcf1f3c3604ee581be3b7274dc0811d353b8e34586ec9dc31f5c3cac7d10f29087637680af0d161aea10bc217003a08720c1c07f03053b7e0f682288307042c0c14edd853e02bc37d8edb8f9a1aca76cc061051e3b5e0f982348f5b1f6c2eb86938d261eb2348c6910f86191276ac01f005e0852769c3ff07a139d603f8182867f184c73a433d867e031c19e4ed181920d02387c40d1d511a5e34b870e83f707e40fd860e9d9f1d6c32186958d2a1f2234cc6990fa53b360a282f69d9702441ec4ec98c2a18fa763c6130cb93b163e087038fa21c0a34cc6990f7e190a761c62106ee11ba760c1cf0682032c2764ebf8c26190a75ece9d00613aee3ab84589d73187c32e470d8faa1c3275bc4f50eaa1f443bb4eb583a204ac0cf4eb3886a1162758c22505b51ede3db86008eaf1f143ab47538ea61d8e3ea87629d5f18043b387c50f6d1d763ea875c8e0b1f143824ead8cb21754755c7d30faa1e9a754c63f085f13d43e187c50ef1109621280b9085d3a9e21984569d4b07d418847118f9a1c42751c7291d431e843654e9f817e03140184e9d83ea07dc3074e9b87ee0eea74cc3fb01993a5e08484509d2b0fcc749c1c309cd1db63e6876c9d2302cc06081e49d1f0fcc2164e8d818e0792038c05d01de01c2745c05d00e13a2607982ae9d0f1c8c742c7cd0e913a0e14685cc89d30fcc21680b509d5139627480c909c93a0602e80f100e139fe1c985849cfb190429b8e7b8f821e0e3e887829cf30e4c24e4e778c2615942ca8e758c82196c3df8e738faa1f4a738c113030139be30c86429cdb110c22280309cd712d4734c437092d2f36203840d1799) (ReplayFast.packedGroup 6 0xb1418850db80f209d435d50d983e608da1cfc3e5069a0dfc781839ea1af13fc27650d581ee10aa869c05903d21a0a868c54906f9433e08089a4a19b01ec1f386b2a197186c32d50c983820332863c0f3218b070c06650c399fa00f469347d38fa61efa860c5131cf942fe21a8498a17b14ec85dce7b0c8142e6223904ca16f144c29c50b5819a42ce03f8310a1630f041df8ccea15f175c856c6930f8d400e80183789e533ca424c42e181ea039c66a42d985b217e41704d1584ee09ec68a46af83da02143578f38a1571b5c3568086a15306c4080816aa14f0a3c11a50a581fa040465f50a3822239d24d2c057134942860d8816b0daa04ea37bc6f71e71427e12d909d83da3ce284dc529213318dc3075097817202dc33885caa12b024c13641eb84ea07ac12b8250a127032c05c8237003a3a2a848c1c50216052a783c1ab1e0e04f2847c321061542363b587dd0ed21e642cc85810bea1962158c34106123f32155c2b1016e0aaa845c09b034942267398658a10f074427b50858a2214da841c43308b141f6219907ca10312f479384f720ff1df43ee507d9e4e116483dc7570fb141e622384aaa0ef166432d507581d610aa839c53520e31dfc3cb506f81d60282836c745079541ae25b84f69fe70eac7f950698eaa1e0c29a85fb08ad127e262849ea0cf1104230503d813640f2832c09b02f2068a831c14520c318e423e5053a0a6416282fc4bd09ed4176304853ea0b712cc76350598b32161282bc5210b1541561d584a8a0a71e4c39f50518eaa12f4827c77709e941360bc84aaa09712dc24d50498f92190a75dcebb0ecd411e3e08642a08b04bc23050438a4a148c018504187fe13d281fc459022e40f60d283d903a20ffc27c503b888212a24d4c2a5135107760f181dd019940e60ae819ea06f1d143b4503580f601d4817458780f601e42c350338c7e40c63e18796a05f10241e4502d9e7e40ae3b390298f86190a2c3c5130b0d409e21a849ca04b016439587271dc6408e78a800b0455408603d83e90d65407e03e80e70199407600d82148f1b1e342a64fb783a63edc042501b809e0862281c0f50a0540663548724a02f0dec7bb806ca02b070c07a86e4a027015c23587bb1d4604fa808c03d00ae034c80687b7201f1b14353500d831e0212805c27906514026293858aa00f09e435d87170651401601d838306f6400e7bb806aa0030a2c7a94fff808a027a7fec4d91ff7111c2544ff9838a042c0bf44a3894639c27fbc5270b95086e3078e9d0062148c10d4f49835a3d227fac1b705aa04e27d6c27d03da3eb27f9c44709a212a27f8c47902953d9613e81ed1ec93fbe06b803f078a02227c7c52f1f1d3fb632a84ee9deb01e413f8ef484a71bd41294feb8f1e1d9c24b4fe9886a125a7f3cea504311bae06386ea9ea703dc7a94fe58bda0aba7f1c18903a53f861f086b29fbf017c0e580cc9fbb0a2c1544fdb806a0e1c1e2806b1fb33d0c0434fd78be20aba778c6c51de13f56290853e9fa70a341544fd1851a178c1564fcf8196109a281c50303c93f361a08fcb86863f2615f83109f8f0a2c0e78f569d33073c74c4fc58b9a172c7e1c5270b213f061a483789f7f16cc0664fb78d521b7238ec3fb1f6d0d4e1a9871c9d330a4c74c4fbd8a4216427ddc5270ac13ee678e81d49f6f19c47d24fb5806a03447b24fb3878a021a7d8ce9d04313ebe34d8f169f571acc35e869b0e5a3eaa7d6cf170d361bcc12c82509f5701b400383789f5311ac09f4fa78d663bc27b0c6b31ec13e9614985cc9f473a9410a4fa182761b540b64f9f85a20cea7cece9d04353e6e34f806c9f330d241bd4f978a1a07927c1c74908253dc6338829306853dae08081a90d561a9c78286d1027205ac1688f6786020cea7b2c0850d5e09427adc0691dd23be27acc64f05fd3d3e149866906853d163be84f49e3f03d42134f11886a0d7c22b4f0f8ca615ca17cc315023d0bc6178860705f11ade03086b69dd70fbc77546c980ea1b2210ec05904391a2e1f2868a8d0b016c3424efd83563bf2127c079049d1f5606e8f708fa30f8478747cf84f20a8a3e6c07b1eb11f161418f6a8f7b016c78f47bb87ce3c42360c0ff0d811ee603a8f448f6f06ac7c147b383563d6a3d7c1ab1e9d1e961ef8f648f4701d47b347a1809e0852036c05500d901a602a806880d70154035406f80aa01ba0b5c07702d508a602c8228811301d4044425180f209420b6c07702d905be03b816e86f7016c1bd408580ea02121cec07b07390de602d837886ff016c1bf437d80b60df2116c059045908ae02c822a827f015c09f413b80ae04ea09ec057027904e602b8138873701ec1cd408780ea021a3cec409078d094e03c8252873f01ec1cf478f8f8a1eda3c2c7c50f1d1d7e3e2875e8eff1f143c247418fa21d02344c7bd0d111b0e3de86c28d671f3435946838f9a1a0a39ac7cd0f391c6e3e687348e171c6c385477d8efe1df23b5c77f0ed51d863bf87608eb71dfc3ad47478efe1d1a399c77f0e650d4e3d783528f331ebc3cc47918f5e1e423a2c7af0e891cc63d787308f0f1ebc3c3468d8faa1a323c9c7d50f251e2e3ea878a8e331c643d247738e321dca3a8c7190ea11dc63b887a28edf1e843b746e18f421b82343c7cf0d0d1c7e3e7871e8c031eec300471d8f721802346c7b30c01)) (q (ReplayFast.packedGroup 6 0x325c2a488f10ace45a2623c563188e01740ae815918a9311e2b180c5016645e421685e522f20314059842d0be20574030805f00ba319c6238c9718fe07a40d583ed0a9208fc06f87e122c11cce39987c8a2f7177c2e6517980ba1f8c0ae8c90a2ef15d42b991678a3e150a2b1c56302ba459a8b9c7370dcd45c61418f6ca2df179421648f1a2de23c22b1d1710ac60e0c6974563a2e234da2afc5630c06157a8b8c7e30c96031405991731a6645c42165175879e33428b8c0611a2634cc2f78d1b048645c28b9c7e3070620346965171903645be2178644a2d7203486751678fc6458e06280b321122024867ce21070638a2151c061070600ec6e38d8f1bf60a1406c80690d461bfc15150899c4a40161c18e1c9bcb17bc6e282431bf1358e8b1800d06fd1fae3f58e249a0301846e3916b0bde38a23f5c0c5016610b42f58e288fc701743f187eb1cb122166f2825b1bf51fae3f187eb070e3904680864b02ba124406280c1110933866708d63031a3392670c18f030e33826dcc6450d2a3a9a680c7eb0fc61014207815d08c60e1c030805f002e008c4618d531ba6058407e8d990f661b1c75086a90d423d4478b8db91c06085412a82670f4634027d0c6130cb131461d5858a8fd710343f1805d195a1fac200840f0c960314060815d02c230f462c8c5108c6329e442849098a3017402f8c4b035603f40308c6b134a09f463c47eb80ba0314060807b00ee1fac6548c53094a314264cc09b07b12216230844109cd1f8e20687e31109314633b84ea8fc710342078401070a0e0433b84050c960314060805d194613b4646848300ba0e0402f8385189212440b0815d08c611dc62b88c3035603f409d86c70d9a1cdc3b887e309263e8462884a5193e203e1a6839a8fc7017402f8c490356018463480c5018200842758655200a314473a880f0fc632647b88ca7050a405e2a485aca00b01dc3e290cf19320a143388ca690f706c486742f985f23e423f1c05305aa0a0c3f18f068c97192c43d865310ae017472c805d1fef0e147a2c381191939664498c8e9bbb004c002901690f7192c42b887b018a030433a848909d930ee01d806b06de1c7c34e48cf8a2214d2461c8c3118f0e141c38d2a9187017445ecc3d070230ea44dc835062a2132449c385070e386243dc05d1cb20e1465c484786924012422c71f06d9210e42188e1044a2042420c22d0d9604fa406c0b3018a20262f5842c8ebf377472c85491ccd192e326867500c2123424488930c960bf4404875f101a21ec2b188410b2a233c461861f107d210631280610ac61654446883f10e1203603088431082211c422861d0ac613d42ca90890ee91d7e2a3875f044a2032449c489091a19d444988bd11362034422489b8cea22f406080c5091213b4713887b10ae188c1bb889a917b031406180610c5215842b1867b1fed226e06080c509da018446788c3118e13d43ba8e730cb215246ee489381860304030805f05e218b417b82bf0681219640a865c907f196440acf450fb9204e0bc819e901f018402f8335057e0bea3bcc243048236aa3afc06100ba203c44f88e1117a231c42284330c4a13d43bb87790eaa1d7c22b846f070631ca407c8651026226c449880f09e9204e03083771bb5203e21987790ebe3b0c42b480d907a210c4209167107d20260308811101e2024406843309ea1ddc3bc87550ebe3a9c7618365102a204c8b6c51f0ac136ce02e8c8f048236ca8b5c05d191e090c6fd5169802e008c10c516788663b0c27a875d0ee9442e06280b3221545963508729070a0de4003806aa01706b4805516384ee40928b0c27704391a16342822aa2bf0444083819ea2bb0afc186515b850a08aa7cdc4131f361d328acc7210e71455e13d80d51e2945560fd82348e770e742d587710e75454e24a816e865f06ec143832ea2a306c4080813ea29f0d5c307514d84fa08b27fec3a31ff93e860d88101030e3e828a5c0e51d1545260278542a28f06840d281051ce945161fc858906ae0ed28a1c7990ed1450603082370052033289fc7c10f0614d289ec43f227718e430745fd8bfa0b3a89cc365226f144c29a5135828a18e4762c44708f91c1e1b085348bf317e43c385370bea17f43208ec5059d17e638387c7059e17e43205133896e44cc2fd85f70b023b8432c5133896e4234894470984160b3c38387090f0e1d6c29b85fb08b144c61b2906888ab17ec22a8538a25f0eac1eb512d8e8e1e22895c3a507a941ce28990730b0144a625b8496a24f165c892c5170b01448e04d826c9f8702047e15121852e175a88fce23192e0e0c715511d98ce37141c18dc6a23707fc29b51198efe1eaa88bc703059d445608b82cea22737a467e825b1c0144461318ceaa21f101c2ea510d810201fc256510b8bc210b2884ce730cb5441e30091058eb6115a881c63109cd44062ca865a9a13342c6848189199543fe03e80190052086413750fd80fa09b287dc07d00fe068a87cc323067d43de28985368b0b0e4c24b424d849a161287ac08100fe43ce22084aea1e301f41374697803200a410a45518aa2183a16ec61905ba190c34b87caa1df1f2473750ed885a0f52875c4b7093143a6040807f1f09439e01a806b1e861e8a872c07d00fe438e0f081a0a1c31e3c3ec482b863a20aa774cee90271437e14490d8a1bb) (ReplayFast.packedGroup 6 0x41223fec7e30ff920367cf8e3e8a0320340d5805f035e356c280805f018a02cc21685eb1ab920360f781f1018a02cc2838427085a203440883bd0bd617c401b8d051c16105c7a18f1690230314059842d084e0f3c2f585f10bca397414280d900a6394470590211f5d203606280b3085a01842f58dda8e670a1413e8df283df01740f88c8f03de058462c8733189213c402e805f189606ac07e813b1e0a1b7c36787730182008407081d5030a061c6298181092613f465683e109991cce02e805f189607c464781ef02c231640d580fd02763c1436f86c70e6632ac07087e303aa06140c7880d18511f8e27987e2901b01740598017013a095463c80e100ba017c62581ab01fa04ec78286df0d8e1bd40308c6b0182008403c827d03da269479c8401060207540bf818718a51cce02e8c59018a02cc213873300823272399c3bd0d52017402f8c4b01fa01846358053082e30a464e83cf0e6632a220bc18f082d1cce1a58c7908db01e40f6868688cf00f420bc0d3010d0e2e31c82fa83df07c402e8c8f03de0e2c0b08cab18b2038402f8c4b035613c407e806118d6014c23381d50dbe3c143db8ff505a2105a233c19103e1105e69d8c9a8717141c0f7c0c5016607bc21685eb00ba32ba1a8c53f0547182423042238bd614fa0f7c05d191e07bc3298ca483df017465581f1191e017c625816118b20d4427983e108ce11b407081ab08c603f40308c6b022e124447482a30082329431f87bf03de088c47284071162118430286090882234c26288eb018a018401283d1077615cc2db856484471fa402985d10716237c2b388e11086204416882231e010e2e1b0835d082e1d4400a435180ba118c0f88117018a03044788cac854718fc399838a83e30a8c1a881f1188e203402e815d1885311e0628351016607c421682a300ba311a0f8c2a300ba07c461a8c8e83e30a8c0f84c5d80ba315e62b8c5d07023162652c05d195e32941c08cb698df0e046374c4d99020e046434351854601741a88c8f191a0e042838c909893141c65548cb80be0174624838118990d46151850703e3057402e81f0869f42b42ea42a380c20d3c1518dc702ba344a151cd190a0e34641a782a322d620340b08da48547031468c80b3085a1744465803b069e0d440e88d1b219e340488585ef054638aa68dc1af01b20314059842d084e014c0ae8d3722fa442c2f78d391a360fbc12180690d3643343598d3100ea45d268cc8cb070e0d3c712815d1a65344616a87ae919b3ee403448cb869e38640ae8d2a8fcf147c29f45db8f8e19121a7d17f070a0e0c1a883eb018a02cc030805d00a646040dc846b1a2242248678dc5069e10b488585ef223e37e42a480db0486358c68a434f80c2371423581b907d6014c20f85091b1a121c24780d911961f9c69a88cd069e191485685da9a230d441c1838522fe4604030815d1a2234bc8c28487188a34d468c5187988a38128c2cd2d101a34ba8c0c0c50166017c6aa8d572302460e283842ca303107c406517f87060e148bf918102ba460c8bf838507060d4406280b300c2017c8448d471b8a10a469a85ef1bf1460e8bf838507060314059918102ba121c2139088a30303140598d2d0bd610a28bfc383219e05746974c458bda31128bec0611a2609dc1428d1b1a7245be2f18c44a2d3167c2a5516380be1824301847c9faf1ccc1c44f458a1220326f2c60d1b37181c23e4d3b8186030433c83429a6b0fac02981b908d61f9c68ac0db048609dc35989a50d36000c0344ca7818602cc7eb4c4183da0872461c27d1dfd1f4e3e98ebe8ac708fc8b043518ac6141c1a8805d1186310465a83811945311606180b3055d310627e8562986305e48ae48c380ba0d442b184fd19590d462b1835111860e0c1c38c3109f6057471348c38ac613f44614c3d9b220e146c74c339b320e146cd48c39c820e142838e468fd7387427d8e1e8ac70d443f58563070a05748b145638ac61fac46188e1018a02cc030805d187a31cc6528549070230cc65d4c3d86a205742b188c311c21fac030805d18ce152464b910b186b3d1464848c38ac60d443f58c3511860314059806100ba30f46338c8d0702324421685ef0ace31fc408823f22d2318a61ec15d06a130d646180c50166018402e855f194a0e04619d16f196d230e461815d219d230e1c18385018a02cc461842d1863057484448c380c220440ae8de521111fae1a8805d02ba323c44987ea86a30d4461888c31a6530c61a88d3509f6158c1a88d3700ba30f40308d13018a02cc21685ef186a346a1a8c351070634bc1a88c31101a30ca61ac243102130ce1c183851a5930c61a8838509fa141c69d435180ba310c02e8c35090e30e40f8846300ba30c461941f1918630fa0f7c1f103de1a321a7c549050a3c54393837f00220d441a78f1905ae0b4c61bc63f0d1a1efa619c161186530d602e8c4109fa017462080c5018223c63258ca68ac70314060805d09e21f8c2b1864b11e230e462081611866329c02e8c3f09e2118c6218c3180be017461881ab018a02cc2168061186a30f402985ef221630dc6228d1501be0fb42a4917906fe003400889a4a2f31ca43938ea11e2a002409d48f189e2158c02e88f102ba323a623c5eb192923c632587e30ac6311c06280b300c201740ae8c9118ce318c2168c952216))) (q (q (ReplayFast.packedGroup 6 0xd6c0f7816103e203f404e80c50166018402e805308720e54399846d0fbe06ac2838427077a0f3c0908c691902309c13b80df031e119c35486f6824303140598427079e0ef40d580fd00ba014c1a4804106ea12cc3258121015a029c1f686f70d52105c616910b185d048606280b3084e0f3c02e81210d5e30b2090c0c50166109c1de81ab00c20174029818f01a6089c0908c7318ca09ec8858c7486eb01041a4806100ba014c3f4846b06ea30ac1138c708fd306ac07e806100ba04ec36386a9082e30846118c2b04ee0fac3f247df80ba317c357c0c501661aba236c09d06b60e54399843903de05840f880fd00c2017402987df18b631b464f8c8503560d2402080df04ee1bdc2368c7a8fcb06ac06f89a48fc708542a147df813a07bc1ad83950e6610e40b087df03e11f861eb84268fbf03f428380c50166017421687e103561f8c3ef80df0bd632223f1c5eb00c20174644827718e51f8602e85eb18bd1f7e06280b3084e0ef4216834d07ca030402e8053134a1bdc231846b0e6e0e6c24984e70bd632e2399c73300f60314059805d0fbe0f3c283842d0bd632ca3efc0c501660d4a399c075018a02cc02e8c2d0d5f17ac8c14395813a0d6c1ca805d0872313413b81ef02c2317406f81ab03e203f402986af19420d2402087e50dee11b463e46f78d8e1bdc35a46af813a0d6c1ca805d087231340f7816118ba07c407e83810d5e09dc06f81ab00ba014c0ec873300f231da39acf390df2436a090c0fd134a1acc23186bf02411cce36f86db1e0a1acc37bc375027514360c7850181a63eda21cc35b194e3114652439580c201746378c6886b70e5404e838303de05840308d7d06b6329c1ca835b013a0e0c0f881ef02c203f406280b31b3e361c3298f17048609dc34d86c50e6a206c1698ff50fa636746cb881f09f619c42168da10ba20fb480b439586b602741c181f1018a02cc02983950872141c21685f1018a02cc21685eb1c0d0e561ad809d0706141c06280b3085a01842f58dd682430e54090435b813a0e141c181f103de0584030835b1baa0e0c1c280530872461c1c283831c9110e60d580d901fa3c5c12182770d361a7c3628ef70f660ddc1ba9022872b114c248435b870630ca0f7c09d00ba07bc61a805d03de32547a2805d03e2017c08b8164844f00f403a80fd0356105c06986ab0d4e3c1434486b3044e04e20f7c09d070a42240f881ef013a0e0c0618061219e371478b8f531bf107be0f790ce85a706e4235813a83df1a6c362809d070a0e0c0f8805f1c3a351c07e81ef0a121fac6c6846b0f6507be04e838300c237141c28e1d0d363bdc06280b300ba10b488585ef223e37e42a4827b04863bfc6f1409d818a02cc0f7809d06b6224c86782d31c490d6e0b0809c85af098c04242d38a1a202204ec2d3013a0b5c6c443538a0e109a16bcc451b4902760f882d300c235fc0f780c100423c5c13b869b0de60b5c0c2809d19ca33840bf8d830602427a04ec1f103de0b4c16b818500c235fc78b86a30dfe09dc12180db0166005c04e8255053d0b5e02f8d3d01fa01846bf8f170d3a3b9c01b8053024236641ad846d1b050b4e0f7805f0a020b4c1a982d7035635641c38d5285af07bc0f8806100be0e546ec8d591c123c5c12182770fc20b5a1cac1ef03e2036403083870d5e075436f869f1c063c5c6e9435385a607bc06c81f1006e045c061806100be0d4c1ca86af0872371c6a481ab119a06947988db288730e5435781ef05a607c406c8053087206ac0ea86df1e0a1edc16882ff091e21c2357c4f10fc510e602f8c451ab90e562808c451cad0d4e169850103de07c402f87df06a60e546ac8d77087242a4180805f1ab201846ec80370186030402986af0d360b5c3628283101a1eda357c05f1ab201846ec80d9018603040598f511b760aa413382551a0637bc0428f411ed638fa21cc1ab01b21b4436d81d2872b07bc1c387fd0916121c24787f90ff636e43ff43538fbe07bc0f880d900a60d4c21c83950ffa13c440881af07c23e9a21cc061188a376a1cac27d0e6645bc6f84353804203040bf83010fbe01846ec835304fa37ba1a9c05f1ab201846ec80d9006e005c01182d71ea236ec10a825504ce340c3578dee85af06ac07e80d9006e014c34d869d0d421b143598ee70dc21ecc09081d508c6114c27884bb0c961242169c50103de07c406c80c1016601840108017030a063c0c382d31bb2340c6bb809d02fe095418082d71e2636ec6f78f5103d209f437b42d7804203040bf830100c2376470488d31e2e1a6c379909d1bdd0b4e0f7805f070e354c0f7838700c2374c0d581f101fa06140f783871086063c06c803700a61fa46828c4519e6234c78b87af0d361a7416b82d30d8a1ecc67680791f5a11b43598439072a146c1a947e983de07c43f48387188a390a3f4c021018205fc18088d30fd2237c47088b107ba39423f4c8d3018200840c081ab02fe0c041c380d9094a380c72082430f5e13cc1f08f6d05a222c471e8d3b0fd1238646980c1004205fc18088df11620f8420083e307ba100c7278e5309fa177c47248df80f201ec6f648d384ee09f46f048b18166005c04e8255035603f406c803700a61acc35a8f010d361bd40348f1704423ce46f04843830e35d2408c48b090e123c3fc87fb0ffe10cc30b846f0ec2) (ReplayFast.packedGroup 6 0xe9c1d18c2d02fa05ec748867f018619dc33d80170616124489a83429d2326a4824821104d5326e64487f31935005e6168017026219ec15f8e90a07b0f3c2f8826c9d233a4402f805d1aa9326e04083a3185a05ec33f906102fa129c33d83a7135240f4824826b04da02dc0fa81ff10360f3c63a830b06620bfc74e8611125a32ac18e8c9b218224c2830c081074e0e8c6168677125a05ec0be84a70cf61fcc51989a9209209ac0fa830b06423a74518833f0b4a28ac31a8490a09326a4018903f813209b281ec9a9212a033241bcf6b106d40c68118c98a05718c4307502387e210b280bc6350ac9404e0938030a01b131424b4fff87760fc41ec4ff5841625ca7f8c01f01320eec20e83d89fb703241a14fb9898a0dd2330c3f90cc2453c1dd4be9897a2fa27dbca1d062a2b427d9c42d19313ebe20684f8914f014c453485780a6215a450c05311413eb68bb85449f3f18f43404ae3862a2b8a7cdc765209d3e3621a8f7181363cc278bcaa115162a645228597224e3c5c6e94f6d862a2b6a572c31515c93dae18a8ae69ea30c5456c4ec99d922a627a4c67516713d1615a82ce9e87141c64c4eff804a3bfa783c4351e0d3cc672d86449e4315cc29f4f178f261e9a789c1db01993c1e32187c10eaa1d9422c9027022e059c0d14eff818a0eea77ac09b193234741f8853f1d770d5c1dd4e4f866a393a72dc7c10f921d543be903e8eef10d46bb87670eca1d5c3bb903e9caf35dc25b8e538ed61f7432c4ded9aee37b43b281170eee40f2728c5170c2a30da727c6330ce5390e317851f0ac938fe31785649c7b0d5c29f4e0ba05635da676cdf1146132de65b87d88f331e641908cec9c0f071408581809bff07fc2a145ff8bfe11626f9c0f5085937c618e89309b2f365c5174def86860c3249cc31d127137b66bb84351d7537866c18a329bbb0c840b3830c9bb715a43f34dd985660c326ebc7951bab1ea42ea4dd3881a17526c4c4c51b1136ee30d859f0cb136ce2898bae9b4b42142eb823f0a993686326853e9b3f03dc1574d9d86660bd2496c92d1459366618e89249b2f0c744974d8986ee396a6c3c5a5223d360e18e89329aff37f46c284f31bfd2ec62cc85a5176135f611282de9aef10d48944d75944a28845138a311a6a28ca6b1ca5d14f22a1454e8a9f1a6b10d469a91289abb115c237838109e9356e225860e9ab3050423e4753886a409c3a984569aaf0bec6aac2ff02c9354e1a18d3b092134f62d283749a77112c0a390609a730d9469bd0690f8134d6309902a9a630c744944d2f8be20f62695c31d122134a625b87d2993724a408d8c9a9a4b144c7be4d1d8bd60f623bac7630ee9346e00f82189a331d8c8134d139d9e1172685ca211a0b0c5456a4d0386ee152a680c59906e9246e1b28ea6921b246c486480990122ed2679c599067d1a6630986991e4d33b63ed865a99cb289c4858a2320fa06448404ce18426150a65ccd1d1a52195c6924cb78f863afa659c59f219532be5138cab863a249a654c0571e0d329e3e08ebe906b014c41a4ca5a0623b22650d0710a6d327e3e08644993b184c73e4c77922a31da64dcd231a1613cc6924c899442321618e89208fe71fcc4174c7d9d160592098c105026131ee18a831d122d246e18e891a8fe70c743f94915863a0c5448a492d863a24b263cc6130c32284a50ccebf1cde284a486ca190632243263bc90b0632285263ac1bd03c931ce06e8f9a8e770fa439d4c71839a3fc2637c1b31de90b5e06f82d698db186c8b44c6b81ba4592634c07522ad31960dc90128d1703743454c5f8b3244ca0dac1b522a531761f690d098b7035c7d94c598386435a629c1012141313e01e900c893f10dc24f4c4d81ae3f6a127c27f049d1f4607087d08f9f037c3e747cd87ca1f323dec2810f791eee02d87ba8f7300d43dc47e987ba1fa237bc1c90ded312e0e48120882f00f420b4c49839e3dc2281c1c30a051ede02b87b68f4703443d146af8aa61aba022c0452295128e0e484a2985330a404f4c47a0ce0eda621c5490d0930d60bc84ac985f05e4616c4ab185718341884c29803e012c83383b8984f102427a4c23862a212a412c31b1049232603d88c91cd62362610c1790ff12ece0f9823485e70afc1794baf841614da478c77f0a6d1ec68158e6a8e8f1d1c3d848eb851208ea474c02b00360862472c1f3047123862ee90ad0c89237e06d868491a7183417b48cd806e3d22465c0491e4122c612b8f8c8d0b3774342489387f6073c33884ea908707b48a6481f89b641e240dc04f026120461b590b6901b20245d98597176d20262cf8599175d1ffe31b851f0ab51ff607782ae8ff703947ff47f9888212aa3f5c52b00610dd630983748fd30d2c1df839a8fbf0c441a247338226129c73a46f787ee129427546d58a5a0ea42c545c783960d0a2e2c5c50196171a357c6030c1207ec325c289046d11b636a816e88cf01dc08081b11de510e630a8511227e190204ec54922b5014e2338053013a11b41c1805f018a02cc21c842d0bd6355a236c05308ce027423684388ac706b43e9446d80ba017c06280b3085a17ac62742d7831e0b5a233c507013a014c21cc05f11960e0c1c28d54872b0e0465a43758d3219620f4c1e90ac50d6e33884fd09d9089e857863e83e313ec0f7c49309cd0486252818080a7)) (q (ReplayFast.packedGroup 6 0x144c30990a904d50b7600b8c2105ba37c416e8017184219dc6c1cd830c2634c4289831d213b3df447d4c2987f217ca3f9c0df03d10b765188017184219fc33b8a33088212ac0bd83910fe628a451385131852427416e830b0c0e182c1628a050b2a45bc25e8483144530a66528a2a8fe719dc51982bf002e11046b18c2101020e443f98ca5145618dc505860f076a14ac05c8031185209bc8bec44122eb013c2304ddd896e1d9c3ec904b026737747634017802e04cc59a516b8b4a41f477090ca826719ec0995153857e18b430741338cee04ca111c3f107760d5c11141338cfe04ca882c343061504ce00b91050266454c5968b3b16722cbc25b916b07fe10be2178ebea2df16047708fa0a2d7005c644831b1932273a8b4c081019603241d0803106864596163830aa2b742ec89b515387220edc1dc80cb07f200bc1aa8357165a2cec59c8b2f0c2612dc8508b331416281431a87b11655441600b8a20a15307fc73e50a1a0fa3b845e540178cee005a3c4c365227244143c44e4b980e32da6aec20d0416253a65bccb71215301e18e90a89747282c1a1830b0c0e281611a8564802f19ec33f801693f727cc18d8a78832b2a7c18d8a04802f04cc00b839116a62d7c5be8d3516f5005e33d867f0266065400b893107760fe41dc841d0ffe29d41c889fb16ae301c5b149fb87222e8c6ae8b4d0636184c4fd8ca70a2e10d43b287b522a6409a6aecd35151d2e8e5128a271aee12dc69a876b152e1f745e54017832a42846ae8b6302660e4400b83b707e20fe43ff8ba3180f35dc25b876b0fba2dd45e5c5a50c3619625d1cc0717962e8c2d2835f080a392a6aed15b02660e4400b83b707e20fe43ff8ebf0f8235745ae515b82660e4469a8017076e0fc41fc87ff1d7e1f043ca907d16a13296652907ca14306545c18b65002e04cc8ad4017a142005a8adc391076e0fc41fc87ff16522ddc58a861506be10148148743078d42860998ef49e0f0ad461b4ded86d641a20cac195026637b24efc31b13bd382e18d89d49bdb0e4453a8d75151e0c6c4ea8d3513bd2a3e18d89d294eb28cc3bbc31b13c10656099916914ea06543bb8b6302660e4400b809b04de07fc5b68b571aee1d9c3bf90b706ca2c4a3bbc7770c2604cc1c88017013609bc0ff90c10c263c1c5ff47778c2604cc1c88017013609bc3bb81ff21822d3a0cac391151e2d8c5b68b571aee1d9c3bf8b27032a2042547ca8f169a10d45ad915b16392a3e3098e0b169e144c8508b1a94eb45a40998391151e005c53a8a7d1bda2a2253ac61302660e4400b809b04de07fc53a877721822a0253ad0c114e92a3e1c8916b151e294c8b28a7ca2d745ac5408a4d22ca29ca8b5c61322d6144c70590a1149545ae3098e0b14e945a60999169170604cc00b809b16ca2d6421a8f30a2d30e445b78b591652459621a915b86d6115c3ac87870e8a20441e581ff010609ba6f7c6071bdd455e15f831120c206028a9c167229f0acc1884fcb83023f2c187514d99a211ac66b4959841625628a5c4bd0cb144fe28886151cf935763ca907c8ec31df43b0875b0c3a10cc25e8d5ca26b182c1885133857e18dc17b512d894e183a885c9df063628c286bc31b13ad434655185a5152d42b686b8a32950716945414ce5879644b429c4133826630bc672890b21530c6c483504986aa453a3ffc5672092157c2f987ff1dad24c6017801f126141f628b85a50b01366e18d89ce9afb0c6c4ed4ce582660c7465bc31f135924c61ab87e28af7013404f41338cf604ca16ed09d068504ce099907c832b082c4c341338cee04cc61781950cfe249a0cac67f21a204ce617892d05ba30bc27890a9213a33940ca89331262242c47d86130c861efc739870d196e244417f82b50af6248c6cd83430616181c23e8f59026635f4495509d816e032c15283b504da007c04f457b9ce6184c21984bd0d1a3e842bd8de699cb18342538310996f24c430982bf06220c2c25383211e4e196c49185a5213a24aa0cac2dd185e42b418e83911466287c65b8a071cde1f040ca835f143932de65b8613057e0c4418584a70642339432d90d78b4a28aa868c31d144d42a6617892d185e42a467650ad863a28c2854c2dd185e42b418e8a33145242a450f50ad925224cc48f90a98a2642861b585351cf63afa84fc6171695339615f830b0642339484ec637028a11f2844d069194d41f66178c88a0f33a7c1da50498a3e159c2a04f598a3e159c29f4d63889e05f42554d53841642120cac7410eaa065250cc36b1d4d065622e81950795282e15f909a92cb258c4b489650b4a432a16ecc2f002f005c33d867f05ba03241dd835520f10b7616e907d064219dc33f867b002e282c5978b2d167634a459c4a0b8722412216ecc8920fa0c8433b867f207a19ec00b83911aa60c4430682b30c0e182c15f8f4f06860a94147826d0be615947ac8d63008a4224248847d0266282c50c87c10eca0b745068d77142542265518a971b0e290a505ca7d05ba282a6a9d07d0cee19fc33d8017030200b41dd80cb1aa5420633f8490a0fb19fc33d801706160c3c30682c7030241e66cd84909f9706047e54d9ba0f2071c0e58d9b062141e6185830f0c0e071423e5049a09232aa830c2bf06660c2a824c31d1b0624c469a89249d230c4464dc30b038e060200bcc9b0102) (ReplayFast.packedGroup 6 0x299c5268a8515162a1c6c4c393201934f66798a3294df1a042728d3d1eb2198c095846108621824306853f0622177c0b38ec9153a29f45518a6f21a2290c6c48a969d933b248d287c09d933afc76451a58eca28b450f8e79144934f64aa8d3ca34301fc187519d8f9600c40ba83108fff02e427347cb858a0b1c018477b8a4a07f2331c77b0cc64694610470b8c32185c556466389061dec33a86630ef631b470586770ffd198e3e5877b0cc619d433591a108c2411408b88570e16404e291901300fa3ffa385c60f0a860acc38547ff8ffe277a3e5d19d1de91c2e0ff82cf0e161f2c32289dea33b1dec33a89df0ef631b433b843f233a382c3ffd1a70c321ffa8d3caaf15522ab455c8ab7174710248d347ff863635f43ff8ba313a5469e1c98bb4a33b1dec3068c6d0cc319841884fff9ffe0f5a330c4430cee19841dd83d107ae03ac2164661825610fc84886750c12150c05c86611e1a46741eb51a582f2468e335830ea3431834185519f8c1a19ac1854661825611843048543088619841dd909101720fc478683d9233b065c6aa477b8ef6465e2208179095e30841fb8461025e455c2768477211e0c4430587e2a2ff16647d0510589021392847c2c50a4a183a6d0c39318bd1dee3bd8776976b12d47cd8e6a974310242028ba0907f187441f49f5881210145da49f38b4a423c865477b951e27cc7059105096e27d418d8d7d0ef636825d1c39313991dee1e88ba307fe1dec34989dd208316642ea4ba3a0820f424fac67b13bd27ce8828e0b232e184c5d1919d063627cc4fa89e90b3245fa40ac4bd102a3e828cec31b1afa36864e683931b412e8e8828e0b232e0f441ff919b174645a418d89f4a2d3184c2cc9168a337184c25b8ea8a32f34f47ac8d7d232e2a3a8ccc4bd1679465e25b831b139a27648cac393214134f61e883d70bd614fc304860b1a7a0c42809c6090a4a148c8098460a32744d429f519188c2193482e5029a0521eaa8c7c4c51f4146368578ebea317167c2ea5105a20a0fdc37b84eb22af073c1875105891a0c6c4f0831b1c1630846be8955220a27dc8ab89f4a2ff10248b4c34f0c85455e2cc8ebf0f8e1a4c2ea840d13c544161c88da198be2772502ca051b4140f625e8374a01b10dc262908d092d3fc626286589cab3a7410a4a058c122812723c167093937c621b900c8cc30afc72783f90cc20d541dd4def83a2067a6c1c167196b0afc19a830c98db0afc19a830a97d30ddc6364ba3863627ca502c4610c160d5c18883bb020a03241f89169030125564aa8a0507720d5411180171dea24b2508ce471caa0e0c65a4955844628b44aa903d044635f2502c0171842255649682238cf6088a3eec4b717d10b76106820b12a9088e33f867705ba360c1dc835706aa00bc1db83f90196088c1c88ba314fa2a2455184b721422a5c5058a051422181c31a8a6f1cd61dac3ee908f1d712e8e16e8d8307720d5400b8ef51745360e1118a31174640f411189de996f14ac3074ba3844637c23ccc4c5096e2fca111c677044518464dd831f121d088e30882dd04460ee41aa80171dea0ee41ab8355005a00bc1db83f90192032c1c88181146632945158a0b1bde2812111c67705ba088c015802f0776032c064841d0f3232647e5479985ba088c01783bb083a005c3088ba3058a28cc01783bb07f2032406583d90f32360c65b8a2a9b0711840cc90dc996f157c8824799872232922afc6090c0a45fa111c223207a005c04082dd1dfe088c7f88e6d0c220e4465b851308c21e645198ca514563afc3e087830f2a14dc2c081ff0b2a09ac2f68f2d0abd32de5198a290722360a3ccc2bf22ae04141884223802e184416e8eff01022e8c111918b196e28a451991891cda0e4465286130a2628ac8228eff01020e441ec8461024e06640188357231a16542c08799061d463618886070aca2814147830ea3173bfc04082bf196e0c448b48e6d2313025c1ec516987b234f60cc8460996f0fc41dd83551de9088e77f8223126232dc1ec83bb057e025c8b44cb7844624c41ec83bb0622025c0ba8e9e974732dc308c6770c211ffe32187c106361d944ea89d31cd62742308c67f05ba34f41dc835706aa0edc1fc80c901960e443ff85130c22184c65290470a2600bc5d1878316421c1c5864611a312184430c860f057e2af28c4cf7d13111ffe16e8d3d07720d5418e80170ffe3bd60958460924f101427a49259b96090c64847ff876e0fe41f88391124e24a449989250ffe12dc850892a9a7b19dc69e831d1dea462481ed03d193146268c486130eed46262899184a30f0c6c4e551859aba39f284ec31b13b13bd6289909d126534f633f8677063a0b741c88d3d230a3fc404d8ef504de2d3c5ad8b6f04320b143488ddca30b435c1c88f590eee2a3c70584b7063642844ec4d3d924a24a44998927096e3d6469e892aa3030afc89e517f846215925f7c4c517dd45be4748fcaa0fb182c1855033841225a216ec017184233b416e9033002e30841c88f590cee24ac6528932a0670c7416e83910cee28cc6c1c6131eb228ac819907c933318d4307482f840e266216ec2dd002e308460382dd002e308465b42dd85ba005c6108cec85bb0b7400b8677088212ac0bd8c211b0620ba84ec613213942a615f8331061520be1d18677010220bc5198a291352)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9a8b1c2bf0615453e30e8437098a3ca432e50f3812e0692705ce0b144d3d7e0408f5ea13305e41d3909893bb277470589dd144d43ae4ac831b206525664ac89ba9bb3059c6ec4ca19afa26da4eec48913b92fae18d8a2c84b3144c2eb825904c2328487649dd93ba059c33d90eb21e62fac828d051145d2fae88b914f13a2274c5f589daa29f445c504831b144628b45f5c61d1e7e16647294a09863628924f2c4b7097a2faa4eeced31f9219d487590f3141219ec8a78321061a0acc88b831b137a27444ee89d313b6187c4f2514f8cea43ac8798a090cf641446be91170a26166432f87d906220acc18d89bd13a2274c30f84370f1d28267e48a4f0cf6453c190830d056628245128a2d140e28bc51189e58a26279421b90e0a29f293c8a78a2c9413187430f8a08a29f144c5128a071446187c75c84370fae453c3da5117896e4662882c321061d43ce33a8a74a1df16944ec50ed8a26160a875c675091205e461590d6a13342643e550d782f241342579157152542660948097034541b61b28f3aa0a30c6c4ee504fa232177281cc5170c46165c816c2250a99404e1fb84e6a01b409c7cdd1430b013b4e00b8dee9d9f059c79f4eb782f243ca731c393078d37be86b8a289aef461c50e4bcb951e28925c9cd7d14592b2e4e6831b143d2a8e3b187809513101c1e34769a0da1da253dc02f14f5031605c84ec802f03140bc80170c9a464a53ec40d11c129ae30b902c93ef032421340c593ee0312530c3fb09cd296e1c88ed294a70a6c4bd46618bae19843d3469187ee0eda062c0c50d21293614d85d6947b112430749df8b3246323bbc39107a1198673989f2818b1934330867b150e0312330c6610eee287a330c7770cc2277a507d0511d4d277e5138a251442277c50e4a0d86be101475b8f3a940712f46dd49f78cea005a413c409080a2c42411c409080a2e4a3bbc0170cea27dc3bb817923251dde4fb8e0b002e0c6c3bb8d7d13a6208c4e6839318be19ec4ee48239046209c5658a02818b2b2c0628a0394d614fa4fec4bd179527de70580170ada15a418d87771afa27744e589d90b32103430d8ead096612dc61789d293df0e4c89349e982c240e24f3d1170fad1e2e3c587a69387275414d897c802f1a4400b89c293cb166430f865893c70d0c18749c382f230bc188860d095e24c44dfc3f70769207e1af8ea68eb3059c6f74691802e207c3308691137e1d645298a4314c229f44e08a9c8eb3207c00b86610d2226fc4e18a25143e287421a835f0eb23cec1c9875b21de283a4efc43506be10143ac8f3b07261d544fa904e9387207c3308a20937f293451e8a0d1512296c4ef8a72903f1a4400b8185103e270c18d89bf13ee280c4f789e7138310d44f2475986be10143ac49bf863626fc4f489c113c618641af84050c861f043e487410eaa1df41e6845d09ea13e44e2c03d035e14024dfc31b139a26fc30c86430f821d5479d835f139526fe21a89bf138a27961af840507261d6622b83c70e8a1d624e1c31b13fa27ac4f289c313e2277e1af86191d9e3cea348cc6d0d211dd65208a2e8d23277c15f80170eea289c3488a531546290c53e8a9d07260d7c2028d7714bb40dc1e34691944a1a443b38a33145a287c1c98d768eeb19845238a63146e296452e8a5b072612dc2028f9b0ee9277e73189de8717067c0d180e7014105160a2838a9f37059c1884f17886a39e277fc4092081398e00b8e63196a059c40f831b1afa27344e589d307261d4e1af87529d93147c84c4e63802e207c3bb831b1c1635f44e689d31cc30e4c69a4e43886a43aa6cdc4b713a52a7e02f816494d71494291919c903f19846cd421b89b642e200bc01714d62a7c40f8acb04352e8e6cd8a20953f005c0bc8acb153e14fc2a2852504292a7e0bc8acb0cee15cc8bb8215153e07cc3348e429597007c04b8ffe95430a6c8c64a9f842a2a6e162830a802f29ac34080172326347404b821ba01a0c4200bc66102f205c400b84eb0dee0fcc1e8401782ea01fc00b83d707a2025c2f5853f0a8a1824305860322c6086a54ac3f307460f42549c3f709d92a1e03e8081016202fc8764a7b805611448474a798f960c2a537c0f51d95031605980c494db184c30c8615159503160628eff085a0f423f1c02f003e148c3f14a6b8cc21242528c39314492906204840d146927d654f84b714f119864fa86750cc128e679f84b51f351986330866388823bd2330c9f50cee198c6368661147228c45178a070c32289431f87c10f8e28b43a08693143e10241c985dd079209944d64a3994e6293454289b315122a1c5068a3d0726186420391a50c7d281630c861714111dd627a87750935198677a89f518da18348cf866093eb465c3318a6f090219ec5028ec9149e441421289f5148229ac730840d1471293e5d18a7f096a29c24fac4251d9215a432985c514a2398c2e28a4f153e27d4549859f1c6929465368a5114f62a6c5508a95096a4652535ca4f14f229ac4fa84b51cc129065368a5114f62a8452084c5080a3982731ca39081a398c53f8a5507263c5a731c5991cc62e8e25e84b714c928e651a8a39174628ea502c67b140a46441e883d7025e0244216864d018a404c29f51a58f821d04470826507910d3e203834e94df120c53750d1818213ac8b1500d8c160b143f14ec994e6) (ReplayFast.packedGroup 6 0x9b404780cd09ae0ec45eec17309aa00c45e3c44f0955135e04083b306aa0a5c136808f019a2f1c0a4c4d7029211f25e3ca3315fe0dd25cdc67f0cfa464257fca25098a288a57bcb57098a3ab257ac31515ee2bd47dc8afe970f026c89183ab051a0abc05a81e3228d2bf6137826b011e22ae14682ae89a302cc33e85210b22084410984d10a7d213618a8afc907b0c544b644d18cfe0fe40408521170e0ec42688605089e00c403080c300a6173445388ab107a21341918e7689a30ec41fc80810a4213442dd85550c1e0b248af802103b9134633f83f901021734061803102ee12ac26885050c76457c3074b878cfe0fe429083b3005a0d54164860f0aaa15ca4f3c315059e0ad455240b38a4216340598179185a0c3c1498671039e3f32059c5210b1a14fc2ef85210b1a14fc05985b70ea51d662068ba1170d1d4e33a8572816702cc290853f0e03193434040b38a4216342c883f901660ecc1aa853f2136150c0ff8025178e02041c885950cfa465c33c82b316ae279c133828d03ba06940d0811702ce1d4c23f8a31059e1c043b18b83093e2d223a9cb571706121c547875916721d4c5cd49e781662f1c29085910b1a0fe41d9854306aa14fc84d867d232e0acc33c85df03fe0094040826d011e142c5c18595157628c430f9191019a05c4187819f0642045c4f3865a816714842c880810b1a026c6709123075209bc14685e704220abc05980f3006205d40d04bc78a4216342c883f901020e442ca83b3004a0d542a1853f03fe426c5ee86790cfe465c1599193052e099c14681dd034a068408b81670c8a1f043818765059e465423f8bc72332127c511519994e210dc24e5195978e121c8138a57093e2cea8c9c5210b1a16441fc83b306aa14fc84d8bdd232e0acc33f86790a8607fc012808104da023c285848b232a464a8cbc311061605c47a751958c8a1f043aa87030b2a4654187819f0642045c19f82cf167629547888a44a32b18f40b891910199464e2ca9193019a05c41878321067e2d628c9c63d232316ec2b9509b804a0afc636906121360c2c1988fa5216a178c047826c97bb14842c6853f0bbe14842c6863d0a7e3e7c2db85728cdf19bc3074bc796b23afc3e386930bae2d523accbc7151e2f6a12cc5991d59065600b867f17262f7412c87590a2627844d68613032909663ac8a7504b20c6c5175185863620d22aec6350ab945de3488222a2872874883c5130e0d20a60298828a1af05e42574aa3954639e27b0c0b7016a0d0a794c3590f953b4e28985809bab0a2c1a14d7d886a10cc59e49b786d626da681c5971a0530de3c18dd497bb2f748854ac18c3a187c5604bdd8cfa005a547c61d098a10dc7948658940b02e427749dd867205c418649b786ca2e324d5c435086e2f723b0c421083603323acc679002d18068a18e78802f3b4c70580171afa28b400bc6010906005a0cacf7d129d005e0ca86010ec2277415f801713561d644e749ab8636005e4d681950c021d8400b89dd056628242898a750c26288421a910706ca28723b0c483136d18063b08195057e277486b86011356281428982b31412288c21b8c36935726ac4d846018c021d8686b89dd0a26065415f8a8f06363d82300c01721ae27742898195057e0acc5108a75135a28145048435144618043b08a1ca1af06544db90b78c1a3bd23f5c599081a3ab2294c6350c1e14a43f5503382f20c32107c4c50265065670581951afa083a0cac20f13ba065428986132309256618d894e832b0654241820f12b22774289831b1ec229d465a816714d627427b0c9d1086e119c4de42598b320962799c43502671f043df87651ce604cc24c4eb581c23d82107c20f1459329e1909162841f083c24189dd032a329c51087831cf744e450e420f841e27724d5c9af135612d47378a6b0f92059c3be8eb509ed176e2ed85369bb309e40718edc92b325648848a8e92b34424512419593ba005c0ca8dd912b239ea6ecc31b206639ea4f1c2b50c3e1e3a4dbc179002e183415f90d7209a12bc87484d909ba278c06180b721320ed400f838b014205640d04203889214a44cc40178406005c4eb801704060c6c514425d9e66104a101c20304362e8c4ee825d1bb226dc6368758936f26c44db8435216e31b44d550b78a26186473787c10f6a0acc1854dd9866a26b43acc9db13a626f4289843508cd09765d189dd040642dc18d8c6d145a086c50484350c62281c30c85130c7e43043e0825d0f6a37643ac50b78636277419a8a070c3228b4860820912b53c1e38d86a68bb71e1c2ed425984b21ea43c1879521ee09748764e7b9cf619123acc7650f2a1264876873589661654339447184ea1cd2233c6191e0d080e1018e0a8733059c32287c10eca288c79f8a24872f1d6427b4203a2ee2e8c4ee867718da080a107c9ad145a288c4ad861704124302101c203063627444ed8617216e0b348604203935a20b45168a2f140a288c5128433096a1ec4860863f072e0e6412e820f040609843e087c70f7e1d943ca86930eba126487685dd08e216742088466a2ef2e8c4ee8179196a45dc18d89d113b626f430b84330a263c1a8bbc179196a28b45028a230a2610cc31f87c10f6a0acc88449dd93ba442a884c179062139ee73d90f6a16f190c3e087552106116421a8b3c95472a8c85b47a7a212)) (q (ReplayFast.packedGroup 6 0x26c33f8f5900fa14fc2a2860b0a461494133831102ea030a3f1c60d0c163ca223ac02509a2226c01284d10166025404d867f1eb2011403e81ff042214f424884dd05fe11d408b819906220c3c2ef82b306421f8c5c188290966227c3eb8703059e290c54b8d871539227e32e8eb9159120a64aa8c3515e91f8e3228a6d0f821efc3818e730e1a0b3c4b287e314263ac454c47e3867e1f4c2598955186a27d45414475953e46ac0b2803118e211d44aa835889bb0afc6ad86390616183c1908449006222344508053114e0cfc2d2889e89a319fc8778016804b19fc0124295816a2812050c28f046d009687784d10fc600947ac84dd009a0854292853f0142024464383a30bda013410a8829119a0a54637c4470921314e14985ce852b01f474e85df1f720a52466c473092102860268215014202e41da8c6e89bb3d6401290ef105213443f1807d0a86149426e80970062314c2484829a30a20a226eca750c06182402281851ab2137425484ab0116012c1da9145032e05cc06583f105520d0411b919509223b148cb82ff0ef245ec65c8d8b11993566259919498a718240bb84ab0c16182423c8123022913466298ebb009a43bc0128f59042a149429f8a7509a20e4464344d19ab213446ba487b88d621ea629cebb009a43bc0128f59008a41bc05080b7016a02e407391b122be13ac86c8185042a00ac0fa8e75071629d42488463028a0bfc0a68c531ae6362c8bd4ebba1de449475d8e169b37366c4ea4ebba1de15142a180970a4a1f8c2f586030c120f4475d8e9b233a3a7a8c8c1cf09d6032c1a04d8b87c2195c6c58e0d1b86383c64580e1236d44960128a74a1df148429f8e098bbe16323f1c0250fc5093655a84b309520e4412690ef062e4642126cebf0f821e541268adf224a2b82126cebf0f821e5487c8ab7049a26f2702c3a707a12b9e4f0831715cd35665ee8b7b21422dd2643c5eb07a130f66438e05070638221d6cc3d18a9009633f83ad0a4214940128095013601f46ac8e13950a2832061ce9f0062109c06191a49ab3026c1d68521004a149404a808f1eb201f48cf853d04ce12441dc86030c1243446ac91a71c2617ca868ce9f21a200c28cfc545113717b413543ad8a86052429f82670422009404a808f01363d6403e83ad2366177c44d8490a0f300c4542c44f02ee13744df84ae9137111c30784dd0c72136442b8294875b150c0a48211004a025404d8a77075a124226ec4a909560ed40bb8e9e875b01f41d684d909ba0ed47c38177113600c21d6c6070c1a3fec6ac9078804b19fc7ac85230a86099c29f8149233e0094047807d2366113430783590bbe0eb48da829495072a0c5424295867a239431d8295019a46e626e8173095546de2a48846a367026c53b519f8a46052429f802d005e026c7ac860d059219fc8cf85df236646d60228b9b1f7212cc25289e923262c4c5bd8d8716e946ce1db83f71f71467e306835894ef385c5cd49f593ea12dc2d28a769c2f213418a8ad515a22b6c56c8ae113822b4a44bc12702ea04540a8819e912b22545358896919b385c64b88cd1b293dae31b8d4d0c1d31be24884731ff5318e07f8c6e94ff298c79d8a7e92d7467c4b547799ed6318c3bc8da6a36302dc05a8340a35f215c6a651a984aa29d2239c473235146b60a284909ab718e46ad51a988ee3a728cecd590921384e8ce83fb039205dc2754de7862a26b26b7d0ef06e9353616091a889af018406184d688f711ec23a860e98a735bc6f38d4d1c260c1c62950efa1de276a8d5c14102c9457e05b80b90b9d3dae8af8f6a829305242c651a9858600c28d3c3f3084d46962e785f29e83379c6e68d4d1ade3d04709519f864625b26f5c291046d35ce6b98deb1ba2385c7a08d50a33b0fec7c380c70b9d345602c8d14a333101427c4bed897a2fb28cbc49108f23ee25aecb5f0b4a2d7255ac3750fa62ad41919190956b2adc2d28ab4a32b2b948c9c375215a0c548c8cae10b4a2b7a856d0ad145945ee71a86571c21457e122823f18cd226e029889aa28f325470082431b9d42be31c844b0586183a84dc437098a3b0a41ec83d12b52bd657a8b6283b706940d181db1ce93b3631c8ecca0c7026c1ea4fb9a0c61242564c61b15912bd65ee8af49ed737043bc8c7e9337445c4cd4ae595ca28c2789c5210a8530b60f0868098232b541918aaa97bb2d5c25b8b6297373dac5194109820e04243074ac18c262b025c3d0f914292bf60ef8f12941b215c018470195a22b645698a0d15a90526290853f02921c046ed8af79eb21a02380c5210b220fe4380917a95eb2c9c5ab8b39141a2c4a380c1490b6a1c024cdcb09169a2d7459f84c506ee389a426ca27143a289450f8a21096e283241ac99b044a3042268c31515b62b6456a8d3515cd0526290853f0a4216441fc867f15fa02cc5c384d1042608442ca8b9b0292173226bc05f01820d0417841498c6e19fc33e808109ae20d4453814907622bd20a4c8a70c6e02041d98c2d06aa05244268b49164e2c4c5c184070c3a2bda41ac081106a0ec442b8af583ba00c45ee8177011e068241ac6370cfe02041c883b3004a0d5461680b502920abc57a826d010620d2616c1dd019a023c8a34bdd97ba033241acf6b1d7e1f043a0831515a22b4c20383c889af19f45188835010228bc32290af052e) (ReplayFast.packedGroup 6 0x15c02c82de8cb30eac25745a38b46130432c4eeb852208ea762c4b509ed3aee1ee84149d73438432e4eb18b3230dc87b4e6d8baa446429a4dd98b32456c76983bf0ba9160e1f081bb1bb115367eb863e8a970ec425443038b32184c28b8ebf067e0dd455087c10f8e06ec3ca87910d26160c2a5805b0606153270bc0e307c23b72709c5130f0e321c29b4dd79bae1602704c3cf20e9379e26d8ffa80bf017c187810b0061377e24a8d649b53152471448df84ee237a6d2c7830eaa14ec166845a9b3706f403f80f51e1136560718f7a9b1706640c04d8780aa3d722b0c03701fe061c06c816d0ac201aa372c0f100ba073c3724d7587ca0d341bc4d738216312a6b7c1b91f511ede20b900f0f6d356e07884fb234d3566290858c9aaf149c2c64d2f8722162a0b4c1691e7d34762ca8374997303640e98f1d00d5329625b8f32990f07fc13547d98a221f5c3ec87db0f061e143498da485470a8c2a14c6fa0fa16322a6c59f0c2a449c28b8583231646341f3854d03da038c23842d7807a0b5a635c09b07ad313e0698c4e98b703ac7cb4c29850e3baa601c0571e012fb60d69006978f015c8bc4bbd835613425c3c387007601aa5aecc6b070a3a843d980110006400a57cc7830a752bbe07a8f2495d70a348634ae9896e3ae256dc07d01020f5a564c3e7092a203a55acd4d1ab52a7e173860e953b01fc05d80bd1f9a46820a0c7cb0062048c0ba844b0281225e291853e8ac31b4c34e44dd886a116a126c6370ac103063e58896804b215c126802504de08440608a990426137254cc12b21f5225e736889700612a5e29282110a812a0e23088a790ae39b2060c025049a0304136479982ee048c0d140c1804a34bc012824d018209b223ac79917da300a060c0c1049a2a0c1098211029219fc2f6853f0a461244453847521d241e223acaf508e90306126802504da03040128d2e8e03107489540c1a10219fc012824d152e2a647ea826f0422084c29f8523018243a470940c18e02030254cc24d004a17b41364a978cfe12441268025152e084c108826d0bda14fc3059109216619fc2f683110a7e05d429190d0952f09340128271150717b42a24a77806205d4187444988920d620a0c1410229213615f8ecc8183030464f4701909a0c5456d8ad9096e1c0251ec6391479093633f824d14e929462218460849b3d6412649318b621632126c24d004a43bc52883d71262198c7ff4a51a2160934877866314ee2e4c18d8a2b14a2329253bcd9b1add29465c98acb06362942126c24d221527de094805092cb377c8888da8919b13ac37b83ad839e0c32126ca751eb243bc00b8d5912ca09341d68025119a12442238fb905fe444a466d0ef002e23324b2d0ef004a0eb412689f707ae43bc00b896493ef24c41dc83bb083a30a2126c0251a3a09324f3cd4d148509361268a748dd70fcc276424d8ace0934877801712ca005c8ca84b30dd50936877801712ca159c4988a75137e09344fb8490919b379c4e348a18a42382244dc31515ad0eb67ac89e7002e2b9c44d89e7002e0eb453b86eb9ff612421d6c9e71142005c46683ad0bda1bac53bc4b323251bae0b08e371c76195c70a43ad9262279c45086eb002e2334541808110ae00942f881a50342462408280310a8a07d40f98071235a0eb244dc9e70dd6227c012889b140b17c41ea46eb93ce3d6444f8a05002e1bac0128b9b1d7e1f243be85ed20ba2a5c0e88a77095212cc1ba84f716b92a5e00b8b9b034206940828e751ab212a2541c0250bde0f6253fc177178d290e223913a875b2ad417f88eb22f60eb42798adb16ba43e455843ad875a363c6ca8d7b0a922c32509cf870959281649883b4913f032c44f49f7888e3ee2126c01718de09324fac28d0b19279e29085ed0a7d266e05a89f692cb385c53a48cda3623f72450d15f1fa5227e05c82a8913724c41dd4895807e316a446c60b0a7d21c6015901c90531d8c82544d78772148c2a1447597ce11d460c44d181fa04ea23acc1d177a2f6c4e08c0c84a315f412840c18eaa030418a8a7f14c629141af8a5481832bbc57c8ae91e222baa029c3550765009606080250cfe134404a807d08ea084477a860d087e1104736831100a6229c0b3889510e1030633f802508ea42dc06044758a86030e3048ef48183009403e804d08ea084433180c3033211842228e6d018239d20a4c5210291030e01284750cc608440268f5900fa030c19e812b13d2118426b8e6c81870134241807d0186223426ece6d1de9030e09584611cda01840614475809a009410a802b0a4a07cc29f85df0cc613742c6847489bb01140cb81991cea11840e381c50c0a355a23ac025009a08543318f590a4a11d419e913d221629d419087d3232227a44cd4475a216013410a866303e607fc53a8ebf0f821c0c061843f08c2045c89e89e7140e42b45c340c3830a139409589e9033e05444cd8f40804b009426880c308ea065c26e91350a85137601284d1018611d433f8491032e0744059809501363d6403e82110a7a0c4418784dd0c1a0c844148b831626020c57a904d0966227c3eb8741164e2d8c59c840506be0f32414c829162a1f4c2598955186a2c2425b8b06905319143e4877d10522d948cc8b28905319143e4877d0fa60cfc2598955186a2d748cc84b71635030e0598095011e))) (q (q (ReplayFast.packedGroup 6 0x336460f80b5018e08d40f98cc3048a332466582af0ad60bfa906cfd319814816668846b19b6151c0d382d1027a1b3c396920506fe019c006801118060a04663520b818e47e68fc8236a413330c1228fd199b23f4466452078a923342614cc2919914816235837c9dfb0b44663828100f2031c11a81f31986332c0b18c1f1dfa403e1f68cd09fa7336460f80d9199a069c06380551fa60b445d9823b1986331c2ab824519a2336c66483ed23e21a7c80783851ea633527e9ccd9183e03646668cb7198609146648fd119b63f4c6684fd1816a09bc7e84fd3834e0a1c1f68fd308d6335c0e48cbf214a42de03b8c029fa732a47b7c079198d32de66c8c1f01b2031c86c8cd10a8e155c66d83ed0d6f211c66746879fa6330a080c10100ee069c06386b6826b0b4411a4023998e01e40f98cc3197a4814147846b19ae073c23181e70a8e018c62c8cdb07da008c3438cd3026a335417080f7198233241228efc8d0f02e411881f9051e073c2958687196e0a5425287de8d0f163485b4023998632f42358cd703ce00a401180cd07e60fdc66a8cd323a204d61a6805b00723d8c3458725026a1a1a62cd1f9198e07cc66184630052008c668846b19ae0fec74c8671039e3dbc62c91ef01f1481666381f3198600a4011828119b6472474c914ca3930a0466d8275199247e47b748418396052a1cec279050e332466d80f707ea3dca1a5c13903560584660422d87ba0d2c1ce400f8a8e331c02b91f10e4e33448e4837e801706dc02b82d500163c5478c86e9001e08b2005c00900162102901c27305120a2c6628ccd03da0b548a8c22d0d9645424a8c26904ae09144a85201835606b465e91ff85de33327b7c0f719aa47f466880f3198203bc60f81ab00f2015407b8cd5019e02e405a838516ba11ac807846319ae1a6c352869f0d661d448f88281199a336c38e86710ba23dbc27651fd87be33428fdc46308d647820a7c1b9035e32f4660814f23d2307a8fcc55719b13a161f08e8480bb017407780cca3ef174415551f5860205fe0c2817ea3e706b413c86b2a3e301e413f8f14a3df0fd433884fb09d909061208ccb05d233128f6c03b199d47ae66582e9197942c613b83df00b6038c1fd83f919ae334c03d815f198206bc27986b30e92436c1ef90b1082547a686d8cc901c6091401c806d0d461bfc34d872323ca336c1fd83f919ae334c6ba846b23cf054465e51e599920914071827b0ba60a848f1c257198d47860a58cbc8dcb0fac3728cd6a3bf037403650db8702333a3cfd1d3198a07cc071879f0e4e1dc41f6805b23b6151c86c8cc7051e436c66681b7197a08e48eec2e91995476e8e487a4a3b30b946654c4180f231028ebc23f0486330c60f91d5a3a63e4c66a51d3a39a474660f91cf82c6332a8e6c0e3050a090c1c28c428dcb0f941ef8cd319aa020437242539e1a307a0f1c67118b102a61de80a9199a06cc0db8cbf197a35cc0f186670ded02a61fb80a30152069c338871d18a60d042e885770602105466382530e95472e1bd91c98692333a8e3c155199547166248cda8aab15241a483ed06fd15462aa8550a387023c0d24d09a37e0c5c50a4cdf99be3422191cab306462b72563ce6f158d470606c81d29f3710dc7cd51bf86360c544e3518b80f2462a8dec3ef0d65439e06890e69d770efc75d51bba1be09ba8dbc9a5178e46d60088378a36736d46e78241192946b618881c706154696088817ea33b256c6ae897ea32f0bf417851958d5a1b840e9448f891e12242724999887e26628c9c0bd016201f4157826ca323102427c4f9b87263e6c24b4a13817e02ec040807f1425462e13f8c02a30b43f410a517b9f8a163a442c88519ed45e603f8fc8a2b302042c8513b831207527bac7bb1eea06d22adc62f0a4e156a89ac44709612a862cc8aa0996f18bc65b4f7b805a11342578f7b095144b61458311038e0332895c3a707ad4496290802d058e16347de831107f205f41d9511981023ef2888c26b04de03a404f4fa58a4a08442a14a81878a1eda4fcc36b226d26ce1fc8fa492c31294749482f92c22a0410489b285bb0b7441789f89eef3ddc6ba4429879e03ac1f88428a1df1aa420b502d81ba2e1a2aec5750ab938f6311902c876b38f41da50e19b9e353c16a8e14a1a3149c2db858ca1770a5c70950b786aa12841dd5047a0d2411a175c60f0aca07ec175455b8b6e156a175c28f05d608d255acab500612bae1fd8aeaa09f413c29d4c35875630d2844c35f21110eb60e483ac83af13cc0eb507980aa036c13a80ae853f3f4c122829ea0eb12dc7d0506f8c2e12d4754502986960e748ac836ea00f42ec89c4585886e16127ddd12d062135861fd90069263149c4984cdf9f76358466f501d8b3e186c75645b18b6240227ddc18f19bd310e1f68c4299c7034403645cb8b963eec2e64cdf99c6061c66f4d61831a358280dd0290bb922962be88a49fa700e47e9500f807201aa803c2930b95021601a8084a007040409d4fd79d3a406a37ec10102d90a7e37e829e9fa709140344fa9806a01aa7cbc10f02953dee0e4817e9ebb01e403b8cdc9e6b06ac79a81389e83371c16a8e0e928b03c42168045084a0fc41eb4913922623fc11289449e5303bc14482ae843b0034009821c9e3b0a347b48e829e131abc86f85429e030fbc1f184f485bf) (ReplayFast.packedGroup 6 0x471c65e8021004e04040f48ccd03e20f6c1ef86e5019a0b8460f87af198107c666481e9199a0ab404e8cdb238e32f40d8807719a207e407d81011e32118c2358cd707f60d6a0f4c16f055a06d4662900119a2471c65e8021004e04041ed83df019a335407882e1183e3444660416f855a027466d81b5198a471c65e81b119a203ec016810101960a4c6668cc705aa0c1c36c900102de0fac1f283df0926335c6698cd5077616fc27d8f22813b06d466291c7197a06c403b8cd103f215241f6809d03e2332415681e918ca307c16a8c41199907c604e80cb19a206d46628549238e32f40d880fb02020a2c6638ccd03da480c18382d5050a118c3de8c6519ae1b9c0d386d319aa07c40b7409d99a206d46628549238e32f407d8021004e0404325809d019e069c14a80cd19aa0b541f983f1199a335c6698f671ee9027666883ed036a33148e38cbd036201dc02b81f90d763b8c2d78cc923ae07a404e8c1f000a3b6a2d7d1c7197a06d46628c6505aa333466883ed036207e403b80570d7a1cb435d87710d6a1b4c325854901f600b408083430676195418085ad0b5e05bc2e8857709261ff460f82af1b3e02e466a83bb1ec6334a632d00f19a1192e66883ed036a33142a491c7197a06c403b81f901f60b44601829599a2471c65e80fb0042009c08080cf034e033466a83f307e2335c6328cd2836b00ac0da8295055a192c664429582ce06d414a802b1e4a4002577c3f309f6139a14accd1238e32f40108027005604041ed83ed07d60f7c66d8cd719aa0a445778f57047a033416180f1022a307c227844b065a0a520dac02b036a0a3c8a8d1d9046942de3388294836b33640da81a7055a335466482891ea506d62a38ccd19b2154c2ab81b519a2336c807c3ed2003471c65e807703623fb607d81f9180506d66688cdb07da471c65e81b100ee015c0fc80fb005a00ac08082d11fa2332415682350d6a1aec35e80cb198e1b4c3b8872d060e05bc249858d0776334c1a6857d036a0dfc2d78cd708c63fb2620c28b1992331c156824318813f4e16a8fc798923332114d1c7197a008401381011f8e03dc6668f7305aa3312036c06d000a08a2365c6cb10853f46144802b02693d6e78c8f2585a208e236cc6d90e2e0b547ca41e9855a15240f491d519853bf66208cc69dd3400466c4edf8042009c08080cf034e03341fa8cd48aab15546674e858aa633620fcccb704e600ac11a8cb71d0a336c14381f89d0b32dc139802b23f132de2b58cc48e2706bc742439d8afa331a142c28508d615248a8432d8caa33040d582d1019e02c466482910202018c07c8ccb05ca33341ce832d19b21c4c2ab869f0d0f43643434c59836e1a7c02b81a7178d30a60db8057034e25b434f8cd107be2f1e8f88cc692db069c0de4007836e001c00180390272330c36790df0e5a151c3d28cd0916333340db87cf82aa32f23e2c28d1e490a0611f8f931985094614082508ea72f1c1bc424f9dc6210a120cf150d3e06f65c38cce834f0374070824e820333440808cc5037a32f40e58ccd0506069c0e28cbf00ee090466a81bf1982038402c87c5183e0e141ef8f150e4e472c2a48cdb048233540de8cbd037e330407081c5197e01dc0d38101198a01640e58ccd0506073466b87c5183e0e1474285d10192031c2a385cd0ea633623e2c1bd02a632f237dc3811f8106f61208cd507be040466281a7037a330407086fb08d6335c0e781c9199a32fc852828305aa42da37dc24119aa06f466083df01c22d748e841bd848233541ef8101198a057c0de81c30382307c65f8cd7199a037423587c4848347446688241199a071c65f80770382330406c81cf19ae072c65e8101198a0fac43d856b84fa331a120ccd9018e15ac1208cbd037e330406c81c5197e01dc0e68cd719b2040466281a7019202d412188b103b213c42168101198a0a0c02c81a70ba217843e78cdb237a1bea458c241197a06fc66080d9038a32fc03b81cd19ae0404662828300b2069c36d86b30d6f0fac66842418202331416a8cd9019202d435b82411982344466485ef23051ade0808cc519b2031c3668ee30d6e090c2b546b78202331416a83139dbe331a156c0df01b6093e660815f183d09060df81bd197a3be465f4101a3a247b408081bf1982036402a81cd19ae071465f81cb199a09040d380b5018e01a434d86a30d3e1bcc37f8313046a079c0f98cc7198622c48f8824f19920fbc1f08255055a336c2f48cd486274774080d1cf020107e68ec8ccc820332f460f86b71982070466681c319ae06f465f80c703f208dc11a920b0a8e0b4466d8ef907de0a1c36681010ee2036c61441f99982070466681bd197e09040fc8cc706260c1c4b646b7983e090406c86b719b6482c0f98cc3198e00e4034869b0d461b1437f8c59199a22c47e84c59834e071c62c90a502751ade60f900f0d6e00e465b8cc28d6f090477e80d9034e1adc03480091dd11ade02a8241034e036477e8f5b1db632fc14381c7199909068e782408ad73d4c6644241834e031c60f8cd90ad6436411d8cc32412331c16882450482336c03c8281199232f466582e51ea63f4c66a8cc123fa03740de90a5180515ae66c8c1f0a8e155c66d8cd107da15ac65e81bf1982036435b456b99b2155c66d8cd107da307c2b5920519ae073c0e1920c8ad7)) (q (ReplayFast.packedGroup 6 0x274664827719b204dc66580a719820ab42f083f50ca610b42b984fb0a8e335c66886b7035e05bc23587ce826f0fd408080a9198a090c1408c1e826b3314054c2910aae4502053c0f50bc20fd47c5409d99b20a347a9405d85124542013c1af2199004e07b87c4801f330460f800f002633246228cd8801f0084080800f051a3d5a010c081004d004e03080211989003e6608c1f1992003c1ed8101019a00846628013199a027419684fb05a202ac1ed810109da01742318cbf027a1b3438b8f95198d027660f800f014e02b45d98cc323c60a7a009ccc1183e0084662867109f6004c02ec6f7004f334c1f28cd080270404338800f214a32fc009830123b20d12010c7af1a220b447e340138ce202ac1ed84ed1126118c249846d0f65003e1488293198a3444666400b805a334404e8cbf0222044c00583db07da0fac1f283df19b6335c6698cd5094a0eec2c4860f0cda13ec37b400b813a32fc8e38cbd03f203ec0108027020204d466b81370016017466d8f6f07f603340078cd505c23e0466087e51991003e007813f1981003e0da800b026a335c0f48cd102be436c60f800f0e5a1a94037400f99a2003c66290db004e008402e8cdb026a335c5758cc9036a057c60f88df0a8e471c65e81f900ae04dc00581e91ede3eac08083fb019a027465f802d1aea0de46698013094a02a41d941b580ba336c0078cc5026a335c0108027027e33040af8aeb183e090c664413f80163dbc09a8cd703d204dc8e38cbd03f203ec0d589a480bb04d466b800b03d204dc04e8cbf19a2471c65e81f901f600840138101027e33247c08cd5036a33040d58b5d183e01741fb8cd300f626920dac00b026a335c010809d197e04fc6648f8119aa04dc0078cc503f233442a48027218e03cc86d83f7055e317466985d10e561dc41ce85aa827f33440078cc50a9204d466b800b03d204dc8e38cbd03f2008401391d702de06ac660815f202a307c8e68cd4801704dc0078cc519a2471c65e81f9027e06d466d8549001633341458cc9198e475c46186ef0e5a155209fc0cb026e003c662813519ae33448e38cbd01f6028c0d382ad19aa3324114828d027e336c66386cd0a92093a0dac137001e33148e38cbd03f203ec1498ccd198e06dc16a8f78826f003c662813519ae33440808463026e069c15681e919aa332406584fb04520a342738cdb198e15244219173060d04de66891c7197a118c0078cc5026a335c04e8cbf01f6008401381b5035606dc09b8cc1199a057c27f81e3183e07c466d8cd30a920d3410e901519aa1e943948ea10696332a10ec4ff016e032c749817718e906d60078cc519a20a5466681b505160a4c6648cc719b601e40f6854923ae45820dacf6f238e32f40078cc5043a332c1688295199a334409a8cd700ae07e408086bd0d6a1c6437a832f06b608840da8cc91892336c19d8343198e0c0432a8f390b5a09548fb41b5848606d21adc00f198a07e477e432f85a215248e24295a38e32f40078cc503f203ec16a8f6f180508767b791c71fda32f2007c13519ae471c65e805703f2040410e80cb051e0a241488cc7199a332466d8079036e0ab435e873d060e0cbc660800f08c613fc273400f852a471c65e821d05123324156828f199a06dc007432f843a04d466b8cc70522336c03c81f90512332415691c7197a015c1478ccd036e1af439e83070d661b6c06580fb02020cbc4d24295826a335c10e8cc70522336c03c81f90512332415691c7197a015c1478ccd036e1af439e83070d661b6c06580fb0056040414a8cc11eb60cbe0db846309ce13c40ec4307813a32fc6688493094a1f346694295843a331c03c81f90512332415691c7197a015c1478ccd036e1af439e829119b6032c09a8cd7013a32fc668829508c613fc0f88e9319a6124c3e64295843a0a2466482ad238e32f41478ccd036e331c03c81f901f600ac7ad421d813a32fc089802d00360084013802b046a08dc7428f6a83c70fec0f141f187ee25820f4c021004e040406781a7019a0fcc66a4135805607a466281f1051e04d40f48cc503e20a3c8e38cbd0372334423581f901f608747b78f18843b00ac14a41f183d233140158ccd03e208741568cc905120a5614a82858a8e08da10ecccd19a203ec8e38cbd03e235bc78281b900ae2f1a0f8c1e9198a3f4466482ad05a2471c65e81b919a211ac015800f047107a67b781f11992334410e8cdb0a920c1c8e38cbd02020a140f4829505a20b5419d8ccc860f33448e38cbd01f60a2c6638ccd05aa1b2c6b74285843a336c0f88cc919a2471c65e80fb06020a141458ccd05aa0cbc7c48d6e850b07c46648cd1043a336c2a491c7197a07a40d3829519aa0b547748ccc843b07c466491c7197a06e4668846b03f203ec1468edf1ede26920f8c2ad1ede07a68e38cbd03f206e4668846b01f626920b7d025043a0dfa04ec09d02dd06d60b18c1e813b027466d81b5198a471c65e81b100ee33440fc80fb0042009c080828d1dbe07a406680f719aa0f7c43d8c0319ae0b447e941e9813a336c8e38cbd036201dc668805703f20f6c1fc83fb07ea1af46698cd719aa1cb41a6846b21b60de20b7ccc9238e32f40da8cc503d20b5466682d102de059c016801b0042009c08081f1013a19a466d41f1868a1f2c3ef41e9999205bc0da8cc519a2) (q (ReplayFast.packedGroup 6 0x9e40058cc8800b000c05680228007000c66891c7197a00848e783df07da0fac66a82e119b6003c66b4003801200146628003004747648e38cbd0042033c05b91cf183e08d411d8ed91986091466480f701e633546608cd100462d72001d1c7197a000c030800300de1a8c37f869b0e461bcc8e38cbd0372335c0048005198a3dbc09b8cc900420b8466880391986331c01080cf03d602a42bb85d10ba6425c66d403980420b8405b81f3199e0a1409f4003800a33147b791c7197a008406791cf183e015476d80030072300c66182d10201001609c8cc9026a00248e38cbd0042473c60f8f6f000a06e40d58cd719820b84037869b1dee33448e68cdb18920b44189406f8042471c65e81ab1982029c17040058272332409a91c7197a008406791cf183e01543598f151db6345434d86e9000a01bc115837719a104e609a8f6f026f471c65e802101e633040d580cf239e307c02a91ed1db504d68e38cbd0042033c8e78c1f00aa090c66480f701e6335466081ab1ede1acc34d8021014f033c8e781bd183d00260048cc9199a002e8e78c1f0042471c65e80f719aa06dc0678055198e47c434f896c801300248e78c1f0016091412180a7198607cc662400b8042033c8e78c1f00aa471c65e8ccd036e3dbc359869b0016333a080c1f3004202dc11a400ba39e307c01d800a814f008405b91cf183e090c11a8cc48017008406791cf00d2307a004cccd0012002c662409d89fe07c2005cf6f05a2471c65e81b70042033c8e78c1f00aa1acc78a86db1e0a02748e38cbd036e008406791cf183e0154005810119aa0b8407b8cc119923be45f68cbf23ea470204ed1cf026e307a004c2d1238e32f466681b70042033c8e78c1f00aa45c41218cc901ee3354120802101ee33548e38cbd019e473c60f800902723a8466786a1170d00860108cd080c306ac6604021a39e307c0da806119aa029c0108cc504ee473c60f8243055a310c036c09d19b501866638021198a473c60f80a7048609dc1ef82ad070a1a1466c8547239a336c0368061199a0a4c09a8155197a3f7c03f8cbf0352054466041558372335c2ef871c826b0084662807907be473c60f8385014e09dc12182ad00aa04d2030c021198a01e41ef91cf183e0e14053827704860ab402a8061026b1acc34d806e80c306dc8e38cbc804333448e78c1f199e0e0c09a8cc7014e0a5c01088e512a2330a010d1cf183e0184663828f199a0084660814f82c2332a09ac0610522336c6638079051e333413980a7199e0d242a383ed055a473c60f80551996333c1c1837b0e4e055478a81b71979018603080a7055a473c60f8055020204d466a8f0b19a601ec668814f07ca0d34122809d1986332c66d90d91df62ecc174827b0a8e333465e81b71e2a1c9c0da837a829f04d466a806102020e440a78cd707e60334663809d19b615f404e858f1031053e09a8cd5014e027466d814f04f60d341f2807b055a473c60f80550016040478a872702de1eec0bf837e82df09ec15691cf183e0154810869b0a8e1a1a09accd9014e473c60f810119a20f7c09a85470aae15642a98cdb04f6174c0b781a7048a330c665879f1df62ecc17485ad0b5633341718cbd0aee195c30781b719ae1a2c66983f709423d7a0d3d1cf183e47b40fc416fa39e307c34d872323b504d666880a7052e473c60f810121b2330c01c824503f21a8c37f91e5046e04d48a040a984ea05ba053ccc919a2473c60f8ccf070633440548ccf0692027466d83ed03ce473c60f805506f61c9c77481a7199a330406c80a6834f02a466c85ef03f63e2a054ccc7034e334c66891cf183e33541c281fb19b204040f48cc50d5e02a47b98593114a336a0f4c1e7239e307c7b187250dea33640f6827d0d1607a46658cdb116209441458f4c834f334466a83df239e307c1c281a703f6079c66c8055001604040408f73198a088466382af03d2332c1458cdb199a22c48f887270dd20df43de846305a20b548f042218bda336210eced704dd07ee0658fe519b107e61c291de83cf079c6628cd903d2481c66d41e98bc622aa0f3c54702020a248a091bb113d078e0fd823682ff47ac8fd416f84ae0a8209fc3df07023e62036ccd1198a01b4661813f23a6336a036c27700b6069c1ed80b9001604048e98cdb07f20fec6698cd700f60d3486d814f0d761acc78a8ee30d361c9c1bc91fb05a201b4129414f835e06e48f38cc0827f09dc14b83f919a60fec66b90db00f6069c1ed90b1183e00e48f48d87035e330209ac29719b60fe466983fb19ae436c1a6807b03ce016c0d383db0016040410f81f31986331c13a8257029e1aec78a84710df21c9c0f5837906f615fc8fd846908ca11ac3c68cbd060a47fa010cccb027e3324144827f00f2480406c82d100c20ba409a8cbd19aa0084654918b214a3e048a6402181ee04041ed80211ee504fe90080d905a204fc8f6806b02de333a09fc69b027e1c44180900a82df0e0c668413f8016040434d86a10e221b847ca91c102fe32fa09bcccb026b0ba41728cbd18523332053ccc7035a47c204ec13501e2307c04e8cc919b20fd42f08ccb014e04dc662824304ee0ab409f854719a205bc34281b58706333a0b7c6b719ae003c3e7413f99b217847878cca826f02dc2ab823b0b9a0ba41968cbc826b0fd466c8101026a) (ReplayFast.packedGroup 6 0x49642b81248f4f215c3d3433d90ae0cf21bbc85706ed152642b854885c7215c171417f90ae05fa294c8570a51079e42b81e69883215c785401390ae004a007c857001d30de42b912c9853215c7b54c1f90ae410a53cc85714f1307642b8d9a94ef215c53b414190ae050257ec85715f91f8e42b87e28183215c06049e790ae279a3b0c8570ec1195e42b86568f97215c3e54c1990ae431a609c857216926a642b89a8981b215c80f41dd90ae0772604c8572029300642b8e98819b215c0664ba1960619d45d04bef82f232d25d0cbc90cf22fbc7db821b17422c4c5848b07086a28747b8918697f716dc7274ba197422c2a5fcca730b192fbe33c849097db247418f89ca979324745e3c31d14392eb65808a1916092e9642b809b211632646358d9b03452e865808af1162506f62fd81bc973b0e442d84b97813631ac0d183911c8d2e5604d826e97231a4c85d85d6970f0e4c839482390462e425aec4091c592bc66f68c9e95d72b4418b89ca811b215c32c817d20aa0eac171858f1d32108c04683d4958741f42c84ab5a292118254fc60d21ad2a4e1fd8f8695170eac010858f0a4e1c724dbd0550c1200822a5cb95136e2eb2018c857089e152c0184a858c1e29ce42b8f8e94d30dac581434f869e18fa533c0f71ee5297628b8d0286db0d241b649e982ce27a2527ce170ba928de1df849692db00f428049618706368a4a8c09b04e1028e051806a8d2b1a54841432f8b2a0cba4a4c619044d25062cb85d4927b16dc71f491f98a2182482a491586220c3c30582bf039e3d3c2c6459b888239c226fc4df0ff1100e2cd84030ba916062c085d4905f14940f9854085bb0b7441748df928224f426289488f9f0f443fd40d7949e1f3c53940d581aa33ec0718cf081ab035406b8dfc91a733f40c78d9284af095c67348cb91961d4e038804504d900368db800d0ea5009e27980268dcb185c37248cd947a2ad2461cbf9182630745358c089163183c227c44f089a00c2455c3e30ba61062452cd9f01961e3244fc81b0a8521ee48a890a834f1d540d348658b220fe42c64843809a0862420c297190d1bce3798a1e903314bc2c6480f8d4640647f7402787ba03840138f828fcb071c18491a48fbf02d4064842c8f9f2a2c2628a668f9b2fbc60747c5896e12d45ce4581877e16023dec95520751eee0d781b91a7d1ebe71d8da91b9d0cf619e87cb06211e9e6a68a9e8f3f01e413a8f148f1b03dc21647718d5e3c0c6ba475981363ffa39ec5110e0d1cae1d590088e3327d46cf46ff8812177237dc0ed1e19051e6a680310a5e44f208ac147022904fe09f828f0b251be607e8f348627182c18946f59666169459a46f3863a247a13fc28304fe36fa191c32316dd1bbe086884088df10dc262846e8dd312f449346e794d20c5457846e58c32184c56146d99582189456740f9896a101407c46d388ea3032092c125025a00c22d6c1a90b590dde07a83768ac306a42b046cd839e47ba09ec1ab02791b2e30e914a8d7b0e9c7bd46b980f241e235bc3e31b29180601586008d5f0f94407422d877e08b2351c3df0df51a2e12a8d088ce319c46b0468781a23ea2342c03519c519b61f88e088cd301d47ae4183838a060a32fc3f71199195e04090988c97037c5f6460180362a12111c577044517f65cb8ba5097a2e7a0a7c4a5029d16be0278ebc8b5b034c89d45ab8362400a042c25b0109164e30288d28b133964712457f86d6411a2b5c4f514b6125a2b1cd370c8915662198e5a8aab0a5c1ff85dc8a9f12f44324549a07e1f2a273c59f065d062e79f818b1d89130608b906489430afc3074471846207f2236c2b30f6911a62cf87d91b75119617a839d9c0e0c321bec5111c790dde1fa800e847b08f4185435b835e158a1a5c20704122a321a2c10d05910cee2cc8c37226d0cbe3d385d48203167c080432d8a123c7a189c2f505ee0a3c0f1423d851e08f2183c3930c021602182c1ff227d0ba628785f522021632171cf8f0b210b8632f8eab22410ab61ef8b5c854306ac0ea429f8802130421742958a420082148c5571dd50a1635c89068503020c12d896484a728d41b58a3684a30684025819e849f013c02681a2848744940598e908483314c185422b820a0602114c04b013d088668e8564841f1d645d08bc883f711d460c41f98a5e00820f8c03f01a60624855816c83d710242ea41e98f061c0c2fe85368287050c15f8d9c83cf16d47df41bd86d614d20dac6790c262d620d3c5f708b105fe04083f7218905be25a8bfa82ab30044f28c0a829f0724809413f8c0a183417a41399bd6163209bc3770a9d04d61c9908d093504062888e6c81f30e4c52e8584815b19dc01240a9857e0172053c437041d01be2cc910e80db0e448314069872231aa030c0250d01017682690d7075a2a4a01cc1cf09d9008e1738665068500861d58590801f0a4c864400b820a362a004c0e11fc1001e2e285cd07f21642002c3a52011000e00282d1001233148e38cbd000600840038ed7198647246634007a39e053c0018007004100168e7814f000600840028007999203e413d806c800b00246628003238e32f40108005199a331c8e48cc303e60172002c02101ee33540048cc5000a471c65e91cf183e000c05680cf000e316403440098ad6000a002c003196e000c0568005199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae45828b4716320d7c6ce42b988660ae42a14c599e1a355215cc50f183e1ed40ba82b893d3186432087c70d261f043aa8703022e420c6898b0514462d1c1af831b1e8a2c644e881ff0aa90af6245863d165602b459b8a21062a2b5433c8b3b1a0212cc2628c2f1659015e30c86410f820d3c0f0848b18b234dc02b908b0579015e3aa805713d134de30c86410f821d543c181171a6e420c89b90f706d62c6453c8e6c98b30d3c2458b310c3219043e0878321ee1d546f58a20972f422c5cb8c9918d6077c5a683a308592eb62ce80df1c750d3e1a78b658c7a12424f4cb3116822c2c40f8b1e80af1d543c189e900ae2eb24f4cb17220e2c0a374cb9503291616510908314450d3e09586190c7a161459f8b090dd231640568b1d13d22d841a7859916c9316652890670eb2382a4f4cb090c7e19dc5b0812b14a21f043b28b1d084a101c3318b4d077210dc1c98e7913d238b2374cb091d0a2d6a2c2c63d1d26018474986190c7e1f243be812b0b0a1ba47428b41062e2dbc25e8c588dd33edc5858c370329161630c863f0f921df43e08765025616147428b4116de1ba458f4585960a2c0458a84bd20ce16145834e938256294433b8e931d33419c3ac87f29d27186431f87c90efa1f1c34987c10e82061442a8e9310ba2c6442d8b251d1b100c206870f0baa177427c84bf1d193a4e09586192332209c0e881a501060f241c98ef520ce28942188b5508ce15e41a7485590aa21645888b01104e46440f58c270bba06bc7808e8d8b3a3bba742c6190c7e1f043c1812b0a26441c77a90670862110c15e84670eb2287a736ca231cb30c6c4e842b9856a0ae2723c5fb1e6138fe0568b6885b30b645034d2b9a56281a71ec5130416176a71dc4f91d5206bc7764e1789fa3082704ce9b12a9049e0978127183d37b630c863f0f821e0c87b87551bd525d630c851312ea3df48a18a1e92eb25d488389729abb35748ce8209135937ae10582cd12ee420c4bc4da992b642b471e45558aaa25422c1c59913be33cc8bf85830ba9368e58b83931659367620383cc9b3710344a042b9857228526cac59703d5138e88386f289c3138c2704d8b8706325261bd0c114f307fc5ca4a5d944626f618e89229157288c51582db145d1fce4da8e4a893f18f424f46ef81c622aa36cc6170db111be30e846e88d3186c234408581a202120ebc0e103ad0ab606c82ac8c0300b430042ed85da1bba3c4c07d186d17de0d9919485030a5c140451581be47ca004c1af0011075e0d781d680bf468402f435da34229e216dc62114b90af615e8dee85b30c6c4de42bd832a339a15dc35d0a2a14d202bd0070bee1e22021c0df21ee44dc2c380430fe60d7416d82d905760af402b8ef298270ce419b8c1292b325644ad4d87a13a28aa6b7c81303a213dc2598c2e925324a456e4d619d6641ac7c88e4295c72b8c5174d4d95ba34fe18a8a289a6f2d048418b30862f005c18b4929863224a240ac59910293456515831d1255293e52789289a233aa46574ce3838e3d3a3eec95519c61f2c1d647cd8fba1f320cec04f033934260f9826a9a072a6c421417b82f633e4256860d075933e60bd84ae942f255425649c9929e23de47b831b11f126d600b8ce6862f272450b83171369339e8df868b1359331e663826a97db005c5f64ce387a23814272895499b705742304cd78c7a335a66cc95b063a23ea4a7c31f129d335e0128e4a93930c5418d89c899ab013402781a499a72bf40d24cd181d609b2667ca0d183e28f2666c2bf13e517fe32187c10eaa1c0c2ff82ce85130a2411b4ccb816e032c2154cc98a4242ba275c1cf09d50a26144826a9137226c51149bf937e2552663c57b04d920be305860305ee20bc17a4351912e0d4429f85250249108e211841d019920be41780a0938f02e406481e4850b0a1418c831f138d1f363e68bfe998b111c8dc4cc3816a02e427540c5816a0312660c905063a25a265fc4410c1d32f64538c28996f05840a882f699530cc419980cc993f139427681c9095d210e135884304d92e160e780cc95f72a4418a8afa873b0e7417d424d846209322e1c3210d3117062e185c10199293e18e8a28929346bc307482386420ba22fcc8231709127e5e485f91616321c553861909be3edc75f8ca90f821d94588885910aa2c1c50e8c9f06420c9c1928949093e2c3a4a4c31b1d7e1f1c34987c10f0616646808db3149e252224fcac3061e0e443408167093e11fc58245f99616321c5538fb70bf232a60bc86191622441464fcebf0f7e39cc19f8cb320ee16545868d57161d17e630c8ebf0f821d945838b03143a10d415a831b1b4a1ed44e5836b0a662c0463285f8990f137c58a4b998bfa12dc2628b9898eb026c0d04c65822e2e5a62ec5b90b76033238ac4371fd5137e33b84de86571c541954c478f021e4c87644df89be2f225d0c0b71d19138627080cc87832e8462383c1077e33d2623ce1b078a33e25d0ccfb1c5a0f0c70e44df8cea35dc5d08fb70cf2120c0958b0916262c1430b863f0f821d9426f809b20ca068c7678b0689bf2c0426f882720de2c1a26fc17918423adc26f8915188d15562aa8c9898b3421c8454c53a35e0bda622c09b03b5072e0e5847c988709ac13788b181d20aba42bc8571161113e42b844e919b215c466414790ae051a2d7c8570b5d) (ReplayFast.packedGroup 6 0x18fc3e4877d0f7e39cc25e8f270d9610bc27b8327064a3c042058eec823310d46328eb28087011463340158086121c3f98043002a04b408c8483053e121c30c8c890c7a19043e087950eaa32bc6cb8c7706c60bac7598bc90c821f243be87c70d261034201901b0baa13e406f827b03221fd43f88e3a86c7111c87486810c62136c6f3908f1ac60e441d39127141a345428f8ce0853f010c243829e85b72a1c04d8ffd088e44ac340863109b60b6c53f80b719a616bc5ca432ba06231aa15dc1df23850a7e30c8043002a04b408c829f0c821f243be87c10eca0aec84581d103be0b6c1958363169a10d45cb43639f1a13e42068b0686572d847c68b5485b73ff47d9429f8c821f243be87c70d260614241886110be288459b8b2f062a2b5418c8b2d160625dc206870f0806374c2ee84f90972167414e8eec8233010c08c8619149e120c16d41198086121c02180150c3219043e0878302320a7c18c832b069f29e487b432b96b63e345a74319888e435c32b9108853f186461b8d4c8233120c08c8b30825b04b433f87f2825b19fc09680430c32120c31e80ad195e322431f87c10f7e39cc63b829f0cee37841758d35086a41d4652857908d90bae6cc8a24853f111c33b8de1053e0dd4259822309510a7e2d28f591a2904b60968043002a0a7c30c8a4f05b732248038bc8853f1864241867f053e30dc5ad8b4f1f1a2cc214fccc521fe3ff44d4895103fe186432087c10f061c0c3aa90f714522cc46a684c1053d005600a8487008508161b08a68823328846928976802b1fcc30c863f0f921df43e087550e82005412a80430de62f24657848319120d7c22e8927080a46641e681911389005630c863f0f921df43e087550e821c0c10280430c7a0b6c15d80150232062c79d8fb706be0b7e50f82c9862a2b4a0c5cf511449046687484470c0202b4340863109b611f40a881a5012a307c2a1902b04220b2200ac63d0086081410d86190c7e1f0438187410f921df416d8755002a2c745a68f3b06be2c2200ac6190c7e1f0438187410f8e1f243be82db0d261d540c284630c7a062c50f885d10b62c6c15a84351d66119c728811d0232146c28e8b21002a3d64396842510aa2c9417f8403081a0dfc712418b8c3218fc3e4877d0f8e1a4c3e087550e82061412a863d015a2154413818a85771f1c3c887c10eaa1c0c31e8117024604a422c8eb3086217ec15d90e90436307c2a181ff04220b2481585291e8a36a451542bb944a21bc15d421b8436018216dc483030a09545978a21162e0c5456a82db1ade2cb46d18b03124e10148cc84b9078e0f241b1850085b7120c4318117024604a415dcf45183e37fa102c7f3008618640968205149e32242bf86f2840b186431f87c90efa1f1c3498185040a2d6c43b887516622c7c5148d4d05762dac0f591910812406c7808bac8577186431f87c90efa1f043aa8703053e045c6b78b4f1cc219dc5b7429f90f23d1475981ff169e331485c84d9135209aa102c6190c7e1f043c1897483174664493835f079a06bc4b6845c825b120c02140918256294474c40578c7a02b2021c29f040a010c02b818b1c96186432087c70f22024428f82bb0c3219043e386930f821d5418e8a2f1442287418c8a151446207c379867919c23784680859919e62bfc2ea832102590aee30c86410f821f1c3498755123a248c3fa87f11242242c49788fb0866119c201851b0a3a3a9c8418367023219e46f08d0113be132c14c829d1de502462c2831d012228ba14fc67f008508160c580570c3219043e08783149e37b473d8a208317122c021412d86ba0ffc702404380ae186431f87c10f921d543be812d008608140c5890b144e288c50e8a21145e420c206819109f1081630c863f0f8e1a4c3c8818b144e288c50e8a2f11561034387851f0baa41bc40a84b30b2a289451984410c5e0bac339418b8c3218fc3df870d056a0b7c31f87c90efa1f1c3498bc9063a32ac49187f51d1a24ba021c057025a127c0c586190c7e1f243be87bf0e1a1f1c34987910f821e543c1890b144e288c418882d145228bc18c840d0e1e0b6c201901b0baa13e440a84bf01be1674057832b0085062e30c863f0f7e1c3415a82df0c7e1f243be87c70d26392c18e8cab0636293c49187f5125e38f45c8840d0e1e100c2ce901b09f212fc772412d825a186431f818b144e288c3df8e730cee37843658f592159062e30c863f0f7e39cc18e8cab124619dc7ac8de113fa3452096c6190c7e1f040968457069e28745149007144104b630c84e30c7e1f243be87c10eca08144858a27144620cc18c818b142a289433b87bd0882419c2598a95025a344427683ff0fba33e2102c6190c7e1efc38682b505be39cc3e0878317920c746558a4f12461fd433b8513057644dc87b82051bc2119c1b48f27097a0a7c21d8327064a34442078ef289c718fc3e087831792138c527458591f624bc81c892a869f0d3c69844578eaa293c2898585056a0c743da8c890866248a1a7c783057b0b3487b42b9862246b4115409192b640e45154057869e186431e86410f82015c15e80ad13d207840cf9091034a18f4056875521ca0ae46bb905119ce204c6be845706be2b2c33c809114ea340462c8aff1b0e145c2334c598a3e31642a142b9a122020c3a086190c7a422c8e1809518b2)) (q (ReplayFast.packedGroup 6 0x16546ab487fa0ea21fc894408d875616445618609011924d67598e43030e41aa379c5310de524ce6ab85bb0b3924ae25e893a8de71bcc495831d002a24cc39e81ff146644fc8688a2a92671cf40ff8ebf0f821e0c4b6853a925724d439e81ff002a24cc89f90d1125524d6309873d03fe24d475f8e7d0f82144c3c1853b06c224da49ac73d03fe44fc75f87c10f0614ec1b089351262127a39ec809149e1bcc63b8e4b0e7a2bc4644804b12ea31b46f04975925a184c8ad896d86c22f2222dc36b08b525862938c288e7b1cf4379437d8b3e0df239ec0151c9631dc135804b052e32241b584391a2a43446ab89311bc216548c68d968c231cf4308495386ca36e24a8c51117d111c629584708db3118c36c44b98a5a12e2417c51f105d253687d8cd28e2703843894031a21a00c2046c08d151626da2a7c61d0a9d152603f854883e306a40f840a997de02a23c4c0e90f11241618e890480974444025801b003e419c4a3860b1d21251e2c88865076506f63c181bc89db0eb4276493d8b1a46b462e800692132ba483a83210b2a31ba2c0c5990b011cf618d831d12110e2639e83889273167c8874389924e10141b09107096e12f41e3839f071124be10589b8837b0dac0de49218636254a485c94d063a2a42463c3af12a922f6259859506ea2e6a404d167101122ae33c87f2913f0afc6734809915619dc31e889f00c22022144c09513ed08be1178288915718f47d6489f8c7a19fc7d64883a21e2a2443fc5951a5d202663b887f18da202243fc8091e2619143df8e73125a378463b8ccd1a290c4e0658ed0824f1824093846083b71824189412f803604bc0ed41098212227a238c2c108e121e6290893c90ab302c79d8be49073255489a48279272297a40ac31d1225203618e894690133c4c00a422f845e310a3ffcc2d03491fc660f885683fb183c0fe88a68fbb44642de47c5816a1ffa3bbc5270ac91c3662390f68b7b16fc2de80cc8e17165c1c98dd68da7165c1c984091bad115e1d58659095a18243338c50879330f422b83c88d971d841ea454ba0920f5a27bc4f70a951af62808a0c8d2b0dac55146578b1a163c29683b28c6316f42c5404ba222012c1374501889e1402171ca0d07620b8a300d0f50c01086e2ea83ff043518065398cbe8bfb315c619838712c1167618591ad068512ee29784ba89cf139c2304589938e37ca2c2d02307ad15f60a5816489c731542718d8c8af305e422683b1095d15660658fda8a53181430183588a3b02dc05c85cc897729cc05e84ba8a030ec41ac44f789ee14045f0451b98222cea280c35f06ca2f3a27bc36106ca2f0a217cbcd085d139e3049159114d138e1c18d8e89b7155c2c644cb9e7a30120e5c6070c1a073c0e544c18c36139a25dc52d08163a7c2e644b98752164223ac3f70b1d07ee23a81fb0da612d45fe446d87523ef21b3ce5d06ce32ea233cd4b1c220b546e5445d918e34b41c18d3288af0e1c1c28e02887722f461f443386ca283a217cbb9171a10245d442918522356218cc42f18cd0a7e18c829e885f371c1c28dca800f001c2c6439599460e54656440f88163a0c003852d1d3d102e2c6858f010229ca201cdfb1bf20e0c63f43cd973217f43e28baa800700dc01a8002879332041c08c828633203418c437f81b207621b4ce671bee15f472f4367870a39921b1c5891fee4014648432788d638aa0b7cc951c660e14714415582de055218ccbb117750b6e2028bd682ab2fc460b84c502a905be4f2816f02a90a7e4048bb684371e543bb8ed283230afc35e91ae825b137c5224091963a0dac5974015802a2adc0968487012104b600a8d2b012207840c8812d002a1c2c16c864121161f0408b8755043506460968091002a19e437286410f821d540c88aa684372aac8418aac83232aac556881f155104b62458091812204b400a87f315622d945038aab062a0c74552891106323e345574091802a04b40488d2a825b00545588d2b002a19143e08755032204b431e821b0c8a1f243be8aa9140e2aac18a8aa51ade2abc4e08aa68437045c5038aab062a420c7598aa5155a086c5574191825a005469580150c7a061424180ad0c8a1f1c3e4883910762ac45548aad15721a4c3be8190825b00545548ab315e22aac241870b22b60d845534015825a00545c9412d825a0054496412d825a121c14f41bd837a3692096c015025a2de414f8483166a2d7c30c863f0f8e1a4c0c2887f11021f243be83251646026c72d843516a618f416d4325881207ac8c88c270bba3c0413d81af1ddd0a7e00a8619168a0a7c5af81e1064a422c08b812b0c821a5459a4325802a2d1414f8b5f1646122c33c8b3516fa3afc3e08755103e2c3a14fc015025a2de4440887f030a186431f87c70f921a4c3be81911646026c2ac829f16690a8e1518fa504262a0a14fc015025a2de430c863f0f921df4095908b161e07447d74191a322102461381eb035e177425d827b1ddd04b633f8015025a120c59a88830c3218f45af863f0f821e0c0c88b23013602b472d8b690bf610d45a98cc51ffa26a488d89508323186400a863d025a120c59a857f1c7d04b600a8b450cfe005430c8b5f0c7e04b4591809b0322156459a41918c3218fc3e4877d025619dc8458b7d03a2417a096c01516be220443f8185025a19dc5be412d8c32) (ReplayFast.packedGroup 6 0x359407d8c4b030a074a608c4fb029e3f8c6b240898d361c8c03a85151b86022423186cd1b9a2ee41f7c14d1a8502267e08dc4810b03c463380eb19d200d4067911d00d6371c1f680891b9a03dc6e0827b01e2319c02a80eb19d201d407a8d7b019e1a6c04286b303523592044c0f71b8203c4633805501d633a407a8d7b07de06bc634869f223a1a1c63340858d3a1aa434d8dc501ee370413d80f118ce01540758ce9006a01d407a8d7b019e304435981ab1a8602241e18dc91ae606140428dbe8113022460ac25b1b7d30461f68dc6980b11e46a140698a26026c1ec83ff00d12e4604d912e94f305e46024a6788ae005a3f8ca790a6d1f7610882130fe1077e2e687dd0b91004e6059123193222946059123172a2e640ef8c7500fe2eb4109908b020a32645338b91183e1f340098565112e19f42b94b919816181c0ef908b18ea041403f809b172a448c3e68bad193244ac6cf8b911ce9077e0ef8c0b1821077e0ef86790291077e0ef8c988f3315b405641df83c2077c87e85f1150d077e0ef8b9501361f343cc875883bf077c0f0809b112e17ac2c24c11813632645378584981719ec056446d816611b2602c915185d2fde449865f0b1d2fc647485e70be246245fc4be98616182c00342598c3e12dc12c42e382fa0b8a30ec61d0b323fc25f0c0d91f4d0c9e71c83271aa12f5e7e18c5c959f188c30d8ace907f12f441f4bcf8d5a0c6c6274b859e0e021a5afc3f31709275e71a8c97070a38aa4d9ccd5042924ce1c8859520ae28b2236c52119c202342c6859108da0d743e589b3062246b44998e7112c126e637983b2936b31b414948c38de6251a2f1cd590bc609b23e6c21304222832001c00300d50d160fa83448abf039c2bd416f93724674514820713ad014609590670a6224c400a812b0cfe26d487f816f00a211c4541405182de24c4095867f136a02540d2815f00a105be498867f136a14c40ff855f003a335402481610bb6144c42185ed0be205bc587455f8a6224c437981ff0cfe26d42af86770c7a43fc24180c115363a9419081670bb6144c46187d316a612dc5af455f8cfe24c40958015136a04bc29886450f8e43fc3e684610abe2a0a3e6c5e71c263caa265c4cb0f9a2fda5e6c67b015a085a277c3ad09dd2716188860b0b210a8e10884b9024a0a8a337c3ab138a18242c845358a2639e43b3877f0a690a4e04685211ab2338425c835d0f960a4c18891ad0b3a39c4337478d8be21e325e1c7c10f7e1d94739887e87bb0f741df87d4978303c407283d297770c248514bb98d8a1c8c23583eb236a0b4a5d8c03b00d640b406c8d8089971f342654bad818e02d4157496b92d626225d4c5b70eed2e660658f68972f41241d94b9185160c2a5c6c0b71f9d2e2e67b8c25070633d25bcc05500b6323a574cd2118720e0c68f4acb87ea173255ccdc707d6373255bcd231a3e0e0469041db8c06076a558c40d17812ab611b8f09016e331a508c0a106150e561ca8a10925712dc4954395872a0e141c38e40955316645c54aa3842211c2549c60919c2229a08ac2c30229259e220917d1ca9255e25e84f520fe36ea497c59f1d5904e60f9813889b7149c26d47ad8092054c629420f896e083a207c9f5081d08362b78dae80d301a46eb4209841224bc4ab4209841208344b345858b0a109222ec7ad219510ee22e843a875341241dc43598a4e0ea41ac4a4786ca291a545d045018102a622080a88a9f10342a74a6997b60dac5f3442f881a3ac216dc42f182a0b6c5dc4a5f995245924fec9fd002d283e309909e937314c46ae444b98ba1632007c40b0b220fe400741158896045236ac0451e1a03c41ec412f812a04ba2f2c36506c22c5a15dc12b0575086e2cc821a883f031c06485ce84c318344664141860a0504130841f0be2448a20fc30519320506182801504c2283c31e867719ce2a742f286d5083e16342c7860902823bd424841419372182430586030a5e197c0a0847d02a2271a507c2610cfe18f400a82610a62283c50ac9310ae1283e29882170c7a0bfc182801504c219dc6738a9d137236d416e8a0f13fb46244fe835c941f38cc2ac8f6109d63f7471b85f309e6003c6c949fd87520f4238cc3a91419115e22b89b884c3098400a89fd0a4e00541828c990e32448a4fec63d060a098404d825505fe0ef4298856f19fa27dc64a90cf21cd27de0ad815f211509862988217055618f417f85751c0236d44ac8261041626b24dcc9c50c1226e222bc17908ad00c653f803093d30e941fa83d093cb229c54249c7825243ca4e2c3ab21ad26e61d58c51186a05e40bd8a928de700bc68d45498f921df43e386930f821d0481a8324860b005437985491c9631dc8688909060a3452484c26f0132024c25c807d0f960d748d68c130b7a0e942c745498de600544848c770a9234aa3c4c26b04de12e403e80990f960d742ac87888a93378430c86410f8e1a4c7258d97097225d419f85d706420a5c1858549061d25d62ca859f1aae3452484c6771c9619fc4ba86f3121231dc6558015136e0c846f087d3096e36624dbc4b918de0c2c18785e70a91242663c86410f7e39cc63b8de1144e00545128909140d25d633f80150de624ec63b496d8756284c2238f8520aa07244b683d50126079c2c7496d8bca163a48fc4b3123d24ee509808c926f))) (q (q (ReplayFast.packedGroup 6 0x371488e80d9007601ac042c69d0e3e0db46e3403f8bd6373a01ac25504c62f346d3402782ae35ea004c1511a8500060008ce901ca319c0748dc1007e37340048d7b010a372c0678dbf035e13cc1f086b90dc20762000c03f1b9a00246bd80851b9613cc1f086cd019e1474209874f0dc2075c0138d0f001235ec00080b5030a06240784027810a372c01f8dcd001235ec27983e10d9a033c0c78192801302d405b80b9181a33a401f8dcd1b8e00243774001807e000430684930956009c0c280851b9600fc6e683e100021f946e181bb1b7e00d467480e501d2039c6338dc11af61ae427980eb8dc20dfa01ac001004e06143f28dc31b7e00fc6e681bb010a372c1f080cf006a37040778c6700aa09d48f840358002009c0c28dbf0fca370c13f803f1b9a06ec0428dcb019e096c01a8c6701da35ec279811103b100d60428dcb007e37341f080cf00aa00d460f86c8804f00fc01380cf010a372c366803f1b9a0f840758ce9032737141e2825d1129044601f8dcd035e02146e5807507c2033c36d827f0d6603ee02d8dc681d702146e5803f1b9a0f8400086cd019e039407480e718ce37046bd805509e603ac07d8dc303ae105436d40fb835e0bb423184cd0ee61b8c0ea40eb810a372c01f8dcd01ce35ec27980e518ce1b340678d4305421b7c34f8bb11b8900fe00086cd007e064c6bd84bf1b8a03ac633803b197203ec1bc8ce881f737143668085032603ac6338bb10d361c6c2b08d7b0002372c05a818901f635946e481110302124c3f440eb832635ec0728ce90ba6063c07545d38ac21b3448e45619b8a1b340428dcb0ac2039467483c51d962c022b0c1851b8a000401f81931af612fc366851598ce00ec65c44bf835a06ac6e182ed1a8503ee0c780fa868f15846b241939b8a02c405c80b71832370405a8c0d19d203b463380010c0e183436680851b96033c1e281931aca3134873818d04aa098c6878da7020e013c2d78f9d068e14c461d4193816a02dc05c8c0d19d202146e583c5016230646e080ed18ce00fc60a87a30d4e1c6c27f87c5029e124c0c9403f810a372c2318dc5007e319c816869b08331c8c3518dc683271fa46e4403f9b8e37140728ce9007e02146e583c508c61a8c39287370d52064a156c2ad1b8d03ee07d8d0e8327039467480ed1af6105c68780cf016a021c25f81850312124c078c22b1ac900060008dc7083233a40c98dc5010a372c1e280ed1af603bc6e086cd01e237442e986b681e3016c0428dcb07be0f140788dc30d9a033c3428893216e13c423184131d0e1a8a078c0ed1af603bc6e080750a2a1a9c0784685807e02146e583c506921b3424986b11aca12946e487e90ee21ce423187210d0a0226044836e8d6302146e583c501da35ec0f880ff01d51a160768d7b010a372c1ef86cd019e031427884130ba71d2c35480f083271064674800118ce064c2e980b1017202dc6bd8c191b821b34343869d0d5209943d145d388321474674419399d2319c0428dcb0326371225fc0cf016a105c04386af182d064e0c98c4c883300041bcc3791b890ab62318479055a350a20ac8590a290de60738d7b01d237040728c67010a372c6e383df00b61b34067803b108e01ac2a3869b0d4a1a7c3a883790ba2174c6e8871d1b8606b48f88dbe86f302146e587230d46118c0738d7b01d237041ef805b0d9a033c75d84191b9213c40a78d6503520de2000c001004f371c004c0b5016e02e40428dcb1b9a13cc6bd8c0d19d2307c05a80b7017202146e584f31af6303467480f31b82305405a80b7017202146e584f31af6303467480ed18ce00d402a80f31b820f8436680cf0f461aac35887270d3e1d44342841505321b2425f8026800337346e3800119d200246bd86ef81da319c0798dc1010a372c1f086cd019e1474209874b0d5230543d1451d810a307c6e5400980ea016c0428dcb07c21b34067851d001230a228ec51d18ce03bc61a451d810a372c1f086cd019e09d43a68c2484eb1b3434f8686804f1a8c6e240019b8e016c6e686cd010a372c07480e71b8235ec0008dc900f6009c6e8827b0ba61c4a013cdc9069a039c6bd80e91b820394633805b010a372c6e686cd0b2a37141f0803b07ba0efc639874d0e96009c12287210e6e09d41b7870d04590de63cf8dbe8003039c6bd81af01d2370402d80851b960f8406780011b7e1e7c28e872706f114761a48dc486f31b340428dcb01d237043778dd107c2033c20983bd228a10642e880e71af606bc0728c67017202d41bc87a508c611ac2a38d430a3a36fc32a86b90ede133c24980530766183c0168633029500060738d7b01ca319c0428dcb0d9a033c00080e9186b3704619c2751b7d30b61df8dc4800301543a687490d3e0024000806a98531d24612c413183f0f146e24c179a1e03ec6e44c11831e3bc45de46cd810a372c0e9cdc70702371209dc1531a8503c620b80eb82b6343a042c0cf01d603c46748c67006a0214090d11d00d50216078911d010903ee0c281891aca041409040898a62137a042c0851ba203d46bd80eb19d203dc6e080fb02760224687413b8d3a1aa41328c4e81f706bc0d681ab1b9a370c6a184790d9902266e386a10dc21a6c36280851ba203c4633805501ea35ec0758ce901ee3704067808907ca2ae46e48c1108c611e46a185ab0276) (ReplayFast.packedGroup 6 0x2ae6e280031b92371c1f280111a1e13c427d8dcb01c20efc013841318ce1d2c3a786a90dc2105c67487cf030a054c1508d42807700340018dc91b8e0d341f287250e4e1d3401a84f109f6372c07083bf082500d638f87370022343c02080031b92000401d8dcb07e6109c1de8035073500ee38f8737077e1fa401ac36f092614c426f84e4801b371c0018dc90022343c23184791aea04446a140098cf61242001c00919d2000c6bd80111a1e063c01e8dc5008203c41de80eb18ce447407240099b8e000c6bd8035079e372c07080111a1e3714020805b07be00346b2807701fe06a40c380090d6602bc35f86d705f1002600480ab0102000413980cd039e09fc6e1400d801202ac01a83cf1b9637141c083df000635ec070808100020724066827309fa053c23184791a8606ac0064009806a0f3c6e58dc507020f7c0018d7b01c20ef46e684f308261d3401d87270012319a055c035079e372c6e2838107be000c6bd80e1077a004468783f70746373405581af09e607542098185030e1d246b28bb91c0e350a01ac0031af637140088d0f000203c46e580e1006a03241ed83f707f2371c6e680ab1ba20e040d784f303aa06140c387fb013e3594633801b205a211c01d81810d361f44249876d0b3e133a01ac0f11b96000c6bd8dc50022343c068803508c611e46e38d4307be0e047e081119d462ef201acdc701a213f401a8c670ff603440018011029e067a01ac0f11b960f7c6e2834900b6074c06884b3000635ec07080111a1e01041c8902d108e1a6c39186d10d46188401a84f1029e359403b80ff0352061c360816d1f221a0c7348437056e1464757403581e2372c6e2902d0d421b841ef805b01a2000c6bd80e1010200446878001006a033413981111aca13f40a7411180ee06a40c38be081a3000c6bd80f11b9603840088d0f1b9a06bc2798f7f0157371c6e286df0d3e40b463387271b9a002607386a28007000c674800907e20f3c19640099b9600246e3409d89260eea004c00907be02740558dc502be319c816869b0d8a1a7c06e805500020b4c6e684ff029e05fc6b2827300ee06c478a40ab8022343c07e8008813b371404e869b205a064a04ec46308323712001c15f013a020c63380d118ce118c6e280111a1e371c88e80030d361c8c3628fc101562ae42688c04813b057c88e80111a1e02746b2818d02be319c6e2804101ca0ef4088409d80ea004468781511a8603f404e8dcd0372062460e82731b8e2ae423589a501a2064e0af8c66831305446a1809d1b9a004468780fd1b8a372c6e3838107be055e169846b0d9e1cb47e0413d8022343c0df81c5068e35ea08fcf7700d500f66e580111a1e00f40008dc5189a225463386ab0d8604f4786811f059a369a09ec0111a1e03f409d41118022343c6b2818d18ce37146268dcb07e20cb2081c0111a1e03f40c7803d177a1b1c7508ee7179e047a075c3bd07220f3c0758dc519d21aac35686a900ea034c78286e10222040c6b241118022343c1ff80ff0b5a07c45da85ab0275040e0088d0f020607242528aef08c611e45de8d428207371c02d80111a1e00046e68ab9035e039c35a84d104e6350c0e28c4081e30fc4000835281d7004468783bd079e105c67440e981fa0b4a073c46b027500d60088d0f039a070c0e48d431af635940c382a0804f40b47aa83dc8023056c6338dc701ce372c1ef8dc5004e00442788035205a3d543ea4027802213c40c2802719d2066c0cc8d7b1aca06a46e280e71b9603840ea86df0d3e40b40744027804e3712073c507002102166e8827b1b81009e04280d101a6009c6334085802205346a1815b030a13c46338c4d1b9614246bd82a1010a1b7a072c68701a23f6201dc1af01d61d3a01ac001077a0f141148ce8802300440ac8d7a802300040ad8c6701b2371401d8011091205346a181ab006a371c88e834900d62c1434d869d08d61b4438d871f1b9a469c1de836f0a62137c375848f0392124c6b286fd0d5e06246e483cf19d100d601a8dc51b9603c45e4403582b6319c6e28185006a372c0728c4d19d103960788185033235940d4815b0a2900d6008800102b6319c06c80e51aca00d4073869b0e3619ec74784250cda37346e48dc7077a2b22073cdc502b6319c01d8120806b37140ad8c670076061401a40e59b8a056c633803b030a066401acce9006a021c35580858d3e4474343403580020ef41e1899b171a31046e440119b8a0214248815908c6056c0a68d7b18ce350c06c803b01ca1744081806b00221a6c35286c50ea204f42d580e705a235946e58111030a06642f88ce91b8200d43dc4111860a2c4a081c0e51b8a03c46e785eb1b95004601d80d908c60004035869b0d3a1a9439186c50e3e1d443d9801106de0ef40738dcb234e371c55c8fc081cf0ab43e88dcc81cb3714042815b18ce00ec0ac8d7b01b205346a1849108c6045c88e806b0d361a74362871f027a1ecc008810301ca14c461d8371077a1164212875b1b961f2473782da81cb15d46e74085810a0ef4073408581ca372c6e280f108a6056c633803b010a40b2078c38701d3056c63340e79b8e37140728dcb08a600041c083490256056c1148c6719d200ec81683c5108a1a72072c00101ca469c6e38dcd02b644742418b0508d60fba072c3bd02b235ec229815b18ce)) (q (ReplayFast.packedGroup 6 0x2440a08015073b0e2c77a439995862714671858e8717182422082058886251a048c141002a02441c58b1715562c0c1028619080a10e43218b330f821f1c3a0816f078e2e7459b438b82822bc458085e50ac502460a080910ac62cba1c3c31514410dce53583731cd50dee18a8a2286e7059c1c889c4863f29e458d84b70086182c79941cd9d7e1f243be84bd124e1efc3ae903d0fa60a1c309846f039a426c38783730e75083618f820d23510c7e345837b063e120c106831f153a095400b83870636035c3e9832107320c3430682bf208a0504095838a8733095418f831b144e083454e801707320e1e220857900ba41143e5431f841a095453a8ba31aee184c69c863e841b0c6c10686450f921df43e38693063e20c44168387143e19dc1928a2e870f09546738c6d02810dfe2ea873509e9025e1e883d9012e0c621bdc2551c9502f604080bd017e45ea1bcc01515c903de07b858486e333b41b6c305149d0d6e17f8b750782263c01d8abe86b300bc1a9c52f128d07de10c81f7128d0d463e5831085430a84506434d8cee0d1e0148c76865b45d410c431981021c62104c20913fd0be619a8c7685db004c63b42d3834a31da15bcf5319a10ab656086d917f90a860fa8c9b1d49097623188df097a097214dc8eb04d509fe05b8f4a84eb18dc3bb4263942a15d212ec4b5128509360af858906c508fe609830a845b08fc6d8422991fa101447f420d8636289a052c1790149081e87b8a2c83e305d425c8a7306ba338c2c6415782ae11b20efc3ab193e41520ecc40d12ad075e30b863f0f921df43df8e7320be40f450184bd06b616a42d38eb509e9075621b84c5203a36ec3eb87830eca28dc46741d3863a256a09ed1190279040e08189be80ab19bc02a41cd8c2e1ec20e3c43f06b107161fb88c6820f041c40d41bf8a5609320d8cadb06a106a60e38bba800b16e4002419b805e14020c9c5270975063e15f806b04850636162884283133db4513417b906a2b120b7c6930e8a1e1c38383610a1e220a0b6cca922c504663aa87650231055e00989b4829f0a94136413d80d63c4a09dc29b131104862cf918c823f166441f41118b7a2fe2081c0091c1103ee2cf89510f161752078c9f5116100a62b68024803300a400c918481d732a400a40e7857e0e72072c16106c5037605e80bf0b9d002633f800914ce392a06cd0eb133a28041038a9081a30054676400981b205ec33b867f142603740be80e5135209ac00487cd112e17ac70240098cfe19dc06c8a1301a205ec00480e5135209ac04d809901ba128c64f84730431039654a800881bb30ac25740d987460024252808101b2455c4d440d981b20e9c00484a5010209ac75287cd1085036600484a5058e0c42004d10d011a25541e884a901a2024c223903b083a0022068ca0504d902ae0bc85991da60e44052ca9f062101a62cc80688147136485c408998ba355a042c4a71ce101ae29085910422084c89283b11419015600a82bf2211010e21a8bc280831084765403f8c2e41bc52d87b0807b004c828403b844a0002001c003134100d604a826c80230aac10b816f20a200d48858def063600dc2ed85f5002242f201bc29b12b500466d5820d11c20044113403582de41446f7910b006a44fc4ec89ad0fe6149c673831d180e275441086450bb61f043e485490bf61d943be89cd0282115c4e9856b178612cc5fd8a74806b37bc8858027891619143e08ba3226235da008c01102c63182008c54707c603744238dac801b185456740038b3e16644cf4001800235ec0a880030002057c6bd40038022343c6338037001a350c07e80031b92371c1a683e5000235ec6e2911d02ae009c6e68463038613fc01a8dcb1d2a1bac24986af0e721c840444035800235ec0e180031b920f9481680dd0d361a94423871b0ea208b43f48ebb0b2e124c5308dd0804f01047e087290e5a3a8435280a309a100360068dcb077a00046bd8509007e1092006c003185a3722000cdc5000200d4674800d1b9613cc0018dc9004e010a004c507001210b2000c0010022343c6e280410006372400683e7035e01ec01d8ce900d600f463380551e2a1a7c090403d807600f2035c0d9008500ee0008dc50006372400683e7035e01ec0088d0f01a60f0c07d803a800302ac0008c671b8e039c006400180c644746e2800d1b8e00446878041014a01ac34d8273000637241f38001108e2ee42a38d4318663704068808507ea17a456581df09bd02166e885a11b9e021458840d1800637240e28ddf027902ae05280111a1e371402080031b9202ac6338dc7223a047a055c13b0022343c5de80ab18ce040c01e40ab9d421a8405280111a1e37140208063024102162f785e1010900ee87786b4801b003401d8035063200f60228ce8807737341f984fb000200fc216400d801a373201ac0111a1e063c01e400d801a034c06c804319d1003601d83f3000637246e383e5069a00346e280ab006a1b7434e80111a1e010402d807b000201ac63380e50d6a09cc068807d019a072478d8d6481a3000401d83f3000602ac3f0403b800637246e383e5069a00346e280ab006a1d2c34e803b06f6016c0e8807b1b962ec407083bf1d76319c06886b501cb06ac09d40d18ba2151c0088d0f0082000c6e482730b4237441fd85c90b9a15dc26f85312051) (ReplayFast.packedGroup 6 0x9cc57f8a3284e719e4519867f145e19143df8e7322fe0dd451682658b2a356212fc63d0021096e109880883af1c5c10a403784aa00dc33c8a270c8a1f1c34985dd081a35da007c00f03ad094e0078582849b003c1924249801e300a121c00f1349087e007864a815f003c0574215801e1aea100c00f1e3107560078edc82772e0409d89e08393442c2ba82ab1aee08040ea81c8840315d4404910a83ab155c1198231043e18dc18082d103fe3d1c465821515d20d8c0268b8b040207540a1824320ae099462080f50491090e5c582ab110a0d8c574830105a2090c124c4e302ca313c17786a71c1e1c4480541d58aae447c1b18637057e0c0416883ed070607546ac8de305de096c6a3901109c6090e28480170499080632287c70de209244ac41d5801e2de416882f51c1a054432584e28393232c20141819c42362c714417791ca0a6a01cc559007103fe1298361148d03b632a80d281d314c487f40d38cea2d62043ca5313a5016e4b2828104be36aa023c3570ac900ce01980ed1b2603bc02281531a9e06ac88981768067003c0228cfd1d163c340238db51a4e00cc71b8e2907d603a4355815302be353c3dd8d9301fa11ac06982d7189e2694700825504e60aa2019ce29008a3a2c02380870066016c719815f21e6356a043cd2702be234a019ce291d163884019801b008a33f41a4815f1b26034c0438d710392060462584931c5e0f941e18b850735021e007804519fa3a2c00e8e21008e349c02d8e3302be364c06983491e1a36d401980ff02a6356c6a783bd0f6e021c16886a70bee434c70a90a7000103a6782815301d2353a02dc00f1c420d2402d8e8b008e349c7868db50066011467e83c5112a0e0435589730e420dbc0a98d4f040203f434441998c6a45b20c1c3271c4633fc71a880f1c5505de022815b19fa430c2868d2682e72cc459d8469166504560ba8114826b0b8c18840f7a0e236ca03dc36b0ed23c5a03cc01322462fc45ca407783f61d7c5ba4075874a27a42c54057827a090a007c07700ae221c007807b00f204d43e087bf0f2a39cc07b888f20b222040bb916306420cfc659807481ef01dc636817680ef20c4412800f002a01dc43b80f7063a1fd207bc0b3184501de007883b0c32005403b807b060a19043e0876502ee29e44369027093a218421b848310cd015e33f805701ee21dc0b9883081ef07fc404800e80af060c440819910ee003c07b80570fe9066687b90710b0d060e43980f70fea003c0c18877074e20c418a884b057e19dc53c830b111e21b41908d28830720c407b87f5062a212c059882482e7082c40341358c8a003e00787f501ef0c744184075926e21f2007c8890cfa003c4128830801f05dc0078075193219ec07b912280eb003c03a807b030604d4007866902e20ce40ea81990cea1a444aa848902e507560d481d50cea156219cc07500f20bf467541d5972e09b431686271ba9066613780b318de4514461418380f233ba0b9c8730332217209ac00f00ee01d403c817702f23372007c675001d01ce18882c7061e0ce4088400f8cf6026c0b9888700e6003c439807b00ea075439f83b880e701dc03d88ed11ba22dc0c1903509021cfc68c88c0801f04d40b98887011e025404d887300e601dc03c83bb0622271430582c70cda102c6b3830f001e30046af84f31ad10eee03d83c7115e317c45a417390e6221c04d817302ef212c18a883082e729e442e88810776223a09ac6750cf605cc09a887302ee0f2c0bc809b07dd0f2e04a83b0826b19ec33a809b00f601d409a887303aa1cfc44383b9a05e21720eac86d0ec601dc03d904b106d04d60b9867b0cea025404d81750762075425984e5090204d442e83b9078e23cc46d88bf13820f721e3c07700f601d481783bb0e7e20a446c43b980ee01ec03a88f511ba23048179037217d04d603b88b311c6239c476813511a90ec60c9859083ab05cc33d867500ee01ec03c81d511c6239c47688d520b216643cd8a8f0ed623148138481165d075604d807700f601d442e81990902075447a88dd118240bc81b902683ab075446c83bb11b5075603d8079096e37d20c1c07700f601d447a88dd11a240bc81b8f3e82e719ec33a809b02e621cc42e818309120666447888700f601d481783bb0e7e1d8c464418390ba05e41f3417382e619d437b80950306129c01886471d39060e33a8173029207fc33d81970332025404d83b1106e19d437b818303aa21da0c1c1830c56379423e8b9701921cca0eac18306b219ec0ea887d0c52355c2dc85bb0cf619d4328864d0b96232c0b241d583fe139c0ea885c8763026c1ac8199011e02540398171011221f4541848910ee217444781d580f601d42888ce506d622fc45c81d5117505ce33a867b00e60ee40b98353811e025404d8a7902e205d4135808906b2064c2074173877205cc01683b11cea19ec5d6826a82e70ee433a86f70cf6025404d826b02e600c45cc83b282e7023c04d8353103205cc1d78bd71d050ee633a867b0332026c439885d07ce217403d807502f2135c1dc8489078e1cfc81a83cb166e0dac47743c78ec61e4c1e383cf11910fbe42e83e7910e22041dd883687bb2274456889111460eec58843b988c2419c22183b8879f161c46b43c780ee01ec8138e6b11710eee03d807500f2414c81743a7860a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce432287c70d261f043c18ba3007e2ccc64c855507fe07fc2ea90f70585044e32886750cfa00fc59981371676342c0b7823104662e8c15f818f14422cdc4bb8b030c6e218c59781731662082c2178c89166a149c43283110b2229e449e860f00a6044c8248b9514de33545064173807e376c599416f8cfa04dc01f8b330c6e0bcc19082bf1606063c59b8b2f0a9e3b34595403f9746063c59b803f0b2e2cd40b782a9166100fe6858ba3026e0afc16b8b390c5a05cc59d818f02de2cc459b886305c6432c3ed8693007e2cd41728660807f148401f42e5852e0b5c59c8173031e151c59b85770b8a09b44a083ff160601144eb865306cd0b8e6538136842b038c1f0821485af05cc59d8137067e0c848b18d0a83af075c194416f82de2cec0b9ca21026e31b4682416f831e2cdc29885470caa0b5c0b7817312ed0b5e0c78b370c36167c86587d912ed05be0c78b370b3e05bc16b85d482df063c59b859f02de175c16bc7a90f0628846a9897682df0f840dd813705a2217c13c80e3042a1c5c1c38328826f05bc59c867d031e2cdc0b78b3915560964599862316062cbc2068d0b026e2cac16b84b3125e0b8a09bcb03031e2cdc597840d026e2cc40b78b3904b22ccc07d82e285af3224581818f166e2cbc206816f1672096459990b9165a0b5c171c67516750b5e25b901c826f2aac12c8b330c462c0c0c78b3705ae2c5c20382e316761304497851b096604dc59781d9096e2cac59690b9191104de12c8b33155604dc1128976826f0b5c58b825916662c0c0c78b3705c62cec49c87ab0f0a2aac311859f02de2ce409b848516550b8e0b78f4885af2e8c14dc013191105be0b7829b166105be581818f02de2cda12cc18f166e0b5c5988b0304b22ce40b7caab0c32050458b86410f8e05bc00a42d784b20a6c59c42599bb62cc433e8b2f0cea2cec12c8b351556187c581818f166e103417182d7084a179470e864f1c910b8e6ed8b310cfa2cbc33a8b3b04b22cd4555861f1606063c59b840d165a12dc49b8eac85af24ec395851b065d0966555861f1606063c59b840d0a261fac2cc82591bae12cc25e8b2d07223fec595429b802a288418a8ad505362e8a161c595056f355c59a418f8cee19fc59d8b2f031e12cc25b8b2d14420c5456a8c2f1909063e33d8b391676063c1ba87d30b2a1bd41908c6f1a150aa6685829b816632220c7c677031e24c459a418f967628847ac8b310a2619ec0c78c9d1671063e105897682af00541ad4037806e0c6c00c405595462a4a00cc01918da01547ac863d09161a0202ac157031e18dc00c800b006e3d6431e831d120e01547d681e114f626ca0c7c00b0c8a1f043aa89cd139e274440f89ca830731b4340415780323d646368f9e801718f484086370a3e096c00c9179057e2a8c42b860f0016004c8b183331ce20c42005c6370a3e006415f9179007e096c404821110ae0ea4307905d0c8a1f1c34987c10eaa18f46368311061646b41908e7102ae02e45cc8f0d04da002c340818304ea0b9473b818f17b221541af8be484eb141c1b1418f9cee15942ca910f1651060e1908637030639dc58a418385ca0bbc16b4157a1520afc1858c6d22f218dc7e284ef1952159404782b711960b94177836303060f045888aa9171d00fe432859102ae3eec5cb401984e600dc18a8ad3006e006432287c10eaa0c546858ad7103e2b4200cc019050a00dc18a8019007e20ac3f7403f901208440ff80370c8a1f04381803e803318f467380ad0026202410880370c8a1f0438181ff062a1f1c3498019007f2a4c28f8637007e183a00cc84f10a200644298407052e177201fc60d056644542304037831e122c01b863d15ed00de01b8677145d00de01f818f101218dc01b8679144e29044d682750c8a1f243be87c70d260be41bf427584222a645498ef4807f3d6451780370cf2063c4048637144e00fc7d2829a807f26bc01f827485372b6c28f8ce1152632f4505827284eb259c4d8427385da339a0c7c18f16c90726513864518ee06144168548831f147c31b86450f8e1a4c3e087550cfe19e41398321145e1f9c0e482a9031e136c13a418f8c8a1f043aa867f0cf209cc19081c910120aa488c87bf1ce6063c14d82c315fe3b1a154c2a9145d072633f867904e628bc19081c900260b8c5168cf31bc10b8e009911902ae31da0e4c67904e60c8433f81c9145e147c31b86450f8e1a4c171827584ea39dc2ca8969149a26ea171ca2f1a7a28b20e4c27305ca19fc33c87e7145e18f4190851f0c6e0b8c0e484db145a33cc57342e385ca0bbc33f801302120b5c46580451e5209c216bc50b02c90aa65168cf3058509ce33c827314ea09cc1548e4b1862339a154c67f145e19143df8e730f821d9451282d7144509ce139867f145e19e432287bf1ce61f043b2875505520b0c1718a4905ae292a171c6450f821d5433c827305520b0c33f8a2f0f7e39cc3b282e314ae29947888b0485c70b5c52c881f14750b5e262918f0c3a24cc73442c394e2298c52a881f14890aa628f825b04e618dc154883305372024108851f04b619e431b86450f8e1a4c42b82c31012084433f8a2f18ee0a6c20588bd00610a6e5168b9b1f6e01bc50f42738a3e18dc139829b04b6004c63b82a9857e45e41ae802f10ad0a6e13982819c96015467342738cf2) (ReplayFast.packedGroup 6 0x1e5434990fd064212cc8208a77185e0f841e684830bf20664107889917122e9c5cf82031cfe3c5c1598c63059d06663ba8a2682e72fb4575416f943a2c2c5899187002a2f2458986450f7e39cc587867f162219e44b988090422084c8c98b151f6e184c83b8303057e0c845868a77040600da0b1c2a522450346095894c8033096c03986330906202400c82110ae6229c44b8948816302c47ea80d082bb3fcc4b641579616044633f83a6812306e4235820080e700c40398157002901ce018863d00e6148429f863d0cee15cc04881110b6e3562088c091006219e400a87f3001631da048c031149e00c464486450f8244c426f407382ae0dc2018c15d0cee00c4039863d00220bfc00a8fd50522000443c82d91b0e08944ac4073802a15dc0c2863d04aa02cc53c90d1009e09b413790df0ade0bfc8c986f31bd233f4000827d03da3ed464a804903ee07c41a8404f80fa023c04a807302ea05c408840318cf205740488d4d009e0574673801504b6202410880310cce3562027c16302ba0054673801306b2013c11a863d05fe000433c8677030a01640b781890c32190c3e4877d0f8e1a4c571824d05bd05be50383151549058e33c815d01223532027c15d002a16fc6ac815d002a16fc02781630cee097a0b1c0cb1932195a027c15d002a16fc33b86791996339c0098819172a0864474804f1889057633b8c6d02ba09cc685815d0cf2058c0ff86450f8e1a4c673855515c5058e32287c10f0606246a68ce70a6e026c723415d85be342c33c818902ba2bc46a686450f8e1a4c571826503d5057633b80e302ba22ac00981850cf205bc5f78ae305be058c0e4416f82ba22ac009818518da19e40c482df02c6289451689c11439058e32283150f921df43e3869303122b8c16f884904990576455867718da2b8c32287c70d26342c6a68af102ba07fc2aa82de82bb19143e08783040e43dc79b415798da31da09bc163006504c64928dfc80b7259402d825719e1042e29e8108820f2ffc08c8b2e820b0a442b9862f1751037612e88df125624fa068c07706f1032605680c598ee01de33b8077018a03240588a9701a2182c28f8a1081a32a5c2a087e7046e42a447240c5953a19ec06280ad0a05031633d81c30cfe0314661802503c9031606281c3016219fc26c80ad135207942f987e722bd03160e1867f018a302c0f240c98cfe02c433b80770192139400480d1017e01dc33f86770192139400480b120ba03440e284af02fa037430586030fba151206ec17d0162150444b87cc81a319fc82e83b5193d032603b8677019202c433d81630332213400a8b750f5e037420f915f07f60334022814e819302c433d80770cee032423c84830332009406882ff057e08c2068d1b302ca084c083813106210326058867b00ee19dc23b847909060094064810902ba20bc00a8986819301dc23c81650cee19ec012807709660bfc8b18321130e1f4c6604077816201dc06491790a7e148c8cf8d3b0f99032605885450cee02c406887e7019202dc06380cb029e225c87e82130cee02c43e587cd06ba0cf41208175021604142f9867b18b615ec17f86d502c9032605886770191034605882a5019322342ce4077816201dc29f40b5863a035a03bd07d00ee02e433d80b5015a19fc0588491036204da05dc1630f5902d64aa80770cf602e41fe85f1083a02b466340778c1642cc28f860912aa19dc0588a970cfe090433d84a9016a26a42f9807719a232a203bc01500ed02d612090b3016a0ccc0758077847a01da058c67700530d1c119816f0a7a0844109867f016202ec8bc82bf119a215c0b9802905ce14a41ae40298cfe05bc11980b101760afc29e9179042608444668173089e032401480d102ae08ac27683f306c62c02115c2330ada19fc3de849082af17ac0ab4173838a13b44aa415782ae15ec1e04157818a12a2064cf0d018a255425440bb82de08cc2b380d1042200a4556856d002a159c17f81728163159c068816f042200a455682330ada0a6c05d80b5016e02c401480d102de14f410982bf0192055c2af804505720c447e58e071ce200b43d3816482af02ec153826c819305bc2b682110052457405d80b50456084c29e80b1057e233433f8a83092102ee2b380d102de08440148aad046615b433f857b052602ec064899b076e055c1998a5f01ce14a43e6429381a205bc014856704222ab4119856d05260a6e17f801502e705cc00042938bd605bc119867f0a7a45e41098211057e2334272895501a200a42bd814f019a177c1fe423381a205bc1a680b3027a35642f191250cee16d42bd80b51f950346450801318ee034411986450026159c33b82bf031d08ce2b6801319d903460098c770026034488c829281a315b400980d082070024081895520920e841d691030cbd05ce0b98986846333b4322818f8f7e39cc68a8de113e624b20b9cb75044a2aea0b7c56d10121e6467640dda232037209bc5e7198d002e551851f057e45e412a800b04b62332071c18f166e05bc58b813702262ce432287c70d26038c59781eb14420c5456a817318da2cea071ca21031e2cdc09b8113167219143e3869305a2217c18a8679167605cc8c685d5067e0dd413c80e307c206ec0eb4173807e2ccc0c78b370b2a166415b416f974605bc14d8b3082df32240c78b370226)) (q (ReplayFast.packedGroup 6 0x120c31d41b59daa14840cad067128d061e17f836281cb044c00a81730ace04f4404867714da18f401280bd052a1b54241863b032a1184218863f0f821d9433f84e500623ef46ac83910bc203941ca843b0bfa03740c3849c832b21c476a911908be16ba0b9c1131faa005209ec1130c7a02c2089c0ed074e122c05e80ed01c60e9c33c8113028215fc24389531631044e3098619157903b6076811309062d02089cab30c3202f40898b5b0c861efc3ae87c10eca06540768015025604f48338030827b12d421b8e6b1d861c3c1c88b670b622daa089c48b01db02f431e8073002a2cc41b88def1a9a29e407680310f8204643aa8f11163d03ee53c803081db3afc56340d38cde00c2019c2ff0065021e88c808d027900c601882030062122405e80310cf62d5459e808703b22d42043c0871bb600c2043c087006202f40b98b55081a080a043c031036a2d3c0438b3d006203b45ac80bd091a044c2198202810f2d3c0698b51006203b45ac80bd0906044c1b2833b16a6149c2e8897b144a082c07d904f052e021c4a386f304d503ee4bd85d105d6082c82782972246021a069c03101da2d6405e80fb01a606f459e410186c602f2069c0bd0062034c1b2810083b3076406942038cfa2d320dec481022506d633d8b5483173c9c83d8a1882e719ec018411182de09ba018c11116b219dc01841118222195401882eb004a2d3a088cb5702e6044401841739412062c01889d302e615dc03b81b48373026c5029122836b0afc5ab86450f7e39cc0b989f316a22d3c0b98b570c8a1f043c1803105d601441a780e313f22c6a0b9c2eb02e62d5c32a80310cfe00944e9820d169d058e04d81630e0203420b9c17316ae00c42418b3d0cfe2d3434c8321144a458c7a8417382e62d5c322803105d606d433f886f169e2d4c56c80e3169a01e4578831e836b0c5451241738caa00c401282ea824302cc03b403182422d4c01881b916a900c60da8b5705d605cc8c98255024200545ac8031024e00620dccb570242005432287bf1ce61f1c34982d10c26277c8bf90772082289418a8279037621ac1948717042906d60b98b57024219143e0878305d62c1c5a78b53220e0d3c58d4173944a2d540b98b59160e021c5ab8a7d063619e44f8417382422d545ab89fb010e277a090c20316aa2d3c090808723262d5c0de8141074e06d433c864116b21f1c3c88aaf12f60df40dc820f0a4e165419f90f906422b64461817282432d5c0de8b4f074e06d411385950cf22d64090820f9aae2d420dec1bd169e080e1758bcb0166062a0dec5310022080c0ff82eb172a06f410181ff05d62e541ce41bd96ae19143e081bd041628920dec95f131606f44c94203944a2d5c32287bf1ce61f043c18f510a6e31b48b1882316b1080620380bc83ef0d9405e41f184d624241378789215222c20f5c2bf08c9051e88c8cc90a4210fc55a81468387387c64983831c4d06e6557837d16a1021e0438b54833314bc01582c521ba008464d419585a20db20b9c015061e1e2413783530e79049622084611f4a05cc291812482e70afc7648f2082af01a40ca40f381e6079207fc9f504d903de70780bd1c1a0e041c18e111f26322a05ec0ff0cfa2c240cc8c8701ee2c1c5e480bd03722c446bb8199161603dc0f581c2817b03fc33d8bc9096e35dc05e8937017a3f0c0ab8fb71622458c0b7826d06420b8207bc0ff0cea03fc07b8ddb017903de5e38b0b12e6287458a891d1f6e29e410080f7161d055e5e480bd02ae096424680fe82af28745538b0902e62c5405e8fb703322c2c15a861f02ae1c140fb415783e21d9c3cb8201160e055c721832102ce0c3a100c0ff0cf629e458880ab161d07de30f81f10efe278c7fa84551e8907c62878513161e29e46ab8591160e16541c88e5683d701a45874199817a376c07f4157896e0662096c54b0eb102f65868bc9037202f40ab812d161d055e07f867d02ad072621a89e283872c3c5838b091b422c020abc1b9084a2c440ab80ff02e602f42a381b9053e171471a864f1cc904b6588812d1aee004c0348b0a817b02f4096c173162902f60dc8b110b3e35dc05e8cb30fae3edc5e4878301662c2c842884108b902f60dc8b110b3e35dc0b9854706423edc05e80ff17d20c2c637830f051a182c16382c502ce09ac136804d0d7a2c1c244812c837319ec07f4199886a3ae20b9c67501fd055e5808409161104b65478b0481ff2c4c32287bf1ce61f043c18d77025a19545e480ff1f6e2a740598b0b02ae458c0b7832104de0ba488d4157979203fc6bb8fb701662c4c0ab849e82df023c04a9163057e32a4188886502ea29ca096cbc901fe3edc6bb80b3190d03fe09680ff179104b6589816f0c8a1f043c1853109be04b45db8ff521ed03fe589816f0c8a1f043c18b0f21ee07fc7db86e903322c4c7db816f002a19143df8e730f821e5458782bf13e628fc3c191370c261f1c3498a3501fe37640b9419982de2c4c58785130c263df44b9417380a22c420b7cb0f17923edc589816f02e62c2c03b8015232603040cc81b881832024109821104aa01cc00c8523018106e6589816f02e62c2c03b8b111756004c5c788a9030a15243224199962605bc0b98b0b00ee2c440098809042608440ff8973030a3afc4ef859906061f043e38297053a0cfc1ba87030eca) (ReplayFast.packedGroup 6 0x1f043c180170136046433f87f10a1e03fc64c8d9f04d9046600b81690136050432287c10c7a289c0c0865500821a04190870122c6058c6858f71023210c4018815d03bd058e0b180168303005c0b486450f8218f45c8803102320604340816314c506065138017013619dc51780bd14fa0a5c136416982d2191400b8181145e289c3e08783040e07fc05e8a7d052e09aa0c0c67702d2050432287c10f06081c0ff8017172a06040048c768303289c322803118ee0afc6f0818f194a34a425b863719120c8409981eb0862336a0b4c6450f821e0c10381ff145a005c5ca87c702d219fc51741698cf21a4c10d8de082af243c50d816914e103a60748016815328bc32287c70d261f043c18017057e42a48308311011a31b425c8fcb1ce2006c4b080070a1e14dc0ff826b052e175c4ba8de0808319143df8e73067e3b1c694859502ad009e8bc804102da106c1d283d0802f009c00b807314ea392c5d18ce7074e083470587f30c8a0afc5788ca50062115c4e640179c96339c298811322f2005c3f980a9087e4604297852d1515005e7258ce71c2e00c433c801681530e9c7258ce71cda060405480308303382c1d38ce7002e360c535401799ce29d454e80171d7d05ce33f9050802f05cc7258ce7074e382c00b8645057e34a425b80a7064204cc736830d086218e40ba9045150905ce673853108fe39b405382bf0225055e48f803082ab0d7c05e413d902600c2096c1030371049e0ba83b10b22163c01a85271e390496027826e823f102465a8167147200c45f78a4e80eb0494598811f00ea293a08fc483168219d405e8b6f16b6103408f412596d6047659b848b023a1234082411d98da0afc02a80f71422120c246815509ca17142b9875f16e504168bc812481ef0afc108822f0ef501568bc82bf00aa3b22055ce1f1c3612546b5406981a619ec52e8a23062a2b5c0828b41024e2d142898b4700d22c644bc80f71b661ea43c08793023a2d2c2cc80ab0b022e1c018412780d2034c33e8b3f06f62b5c53c8359144604145a08b471cda01a458c8979108603dc14b87a90dfd0416736810514ba02cc44d410594ba226c0348b19168e041459f8409168a034c6ed8b430a2e165c3858dd7006203ee1c880a480d339b40348b4100262972034c979144604745a580d3062a0c6c18e80f715ae274449187a9013619f433d8b3f168e01a407d8b45222e09b42348297168624dc2eb411d8cea034a082c67d01a7288c4de8a23020a034c5a080131cb1034e5a48127141e041408e87c10eaa1e0c05e8a2310d20c6c4e8809b062a0d3c56b8b4500f2034c3ff812b01c5049e0828a23169201cc18d89d1057619dc245832a820b288c5a48b19020a00cc0938b4b062a31b456b4127820a04743e4877d0f8e1cc43e087410f0602f40938b410712122c59f41278caa2d240828033023a1f1c34980bd004a00dc5a389391685041605e8a231692038c0398b4b21120c6c5a089d1020a25e208ec645169104165118b49062a0c7456b8923024202cc5a38b45002a0c0c01b8b4281ef1e0c07b8d53168503ee004866f168e055c5a240d3a00e41b40698b4481ef03dc59f820b062a2b5c3b2878321ee2d1429390d10b222d2c5d783910bf60c7489480fb124503de07b867d169103de105831515ae1e0c29890f706362d144e8893121a2355c5a38b4b141e165419f822706420a5c68140df872e1262067c49707220f5a03ac2bf002e026c340863317de04b2038c60904c101668bc916302da300423a402981ca00a437d802902a603940148f0d019e18f4022803300b219143e387310f921df405a83ff1196000403880bd02b612442318ab701be0e041ef8d8d1a8e37e407e81ab00e9037e6fd8d8f1a9233dc13b80fd0356090c2008c10816b018c05e838d02a6056c05a8f93156d02d6465800100e212442318f931b2237f46a580df04ee03f40d58243008a0fac67d84f51821016607283151f26016203ac277048501660ad815301ca057c27888cb00e200cc03980bd156e3c3402280cf1ec203dc02c8df91bf60e046fe405980b236446a584670df10166000805900ea0e041ef8d8d1a8e0b5410f40759c32363c6a48cf71e822a02014c03301c602f41b18275024e044c00a80290a4202d403a8df2816b18f401984910226039400a802903fe19143e080b5023a148405e810509c5049e01480bd06c609d42124105822e02f40e891ab02ca31c423d836303860d1421281af150e0c6c2868b8b009a10a43f140dd880e0d7c788881f01ba0e7c2a64043808600c206ec35f151102d60d385fe806700cc07280b50226005488c8049114e056c2304033802a03940898525005e02d46ac80330daa251a019c0b501ca00a40fa863d088200cc2a8857281a3060405e40b581a2039401481130c7a037456d81b1090614f400a8295054615cc1488105024e04f4230848b0c0a02d4308413d95b60a8c0cc87a0816b02d4110412781ca03440898adb05460a1206ec48b0052109409340b5816a0372093c63d030e02f2068c11301a20054290812b14a20652068c0e50c7a1b5417f8113005200542458adb024e01d405e8fbd06c610b433680b701a103964048112805300540898fd501ca01cc0148cd681cb044c31e813d0cee05cc2b380150a42202476a80e5036a1e840fa8947197e))) (q (q (ReplayFast.packedGroup 6 0x287c6ca8a2a80d72b7c6ca8ad2802f01cc00b8015001e19dc514806b062a2b72035cb6916d6120c5a084f108a6047c03a8b1e80bb003c5274041801e353200bc4f10fe5000e4ac8041107a005c05980031982010e0398c6d0065010600b883d000618f403b804100660afc8bc805501ee284402189a70c660cd4060810501cd010e02080330c8a1f1c349883d002e01548bc80bd00ee261400180930c7a366c4b189a3063a03044804041907a005c03b89850006024c0398969103a0c7406b8645002615244c840038126000c25e8041107a005c02e808700ee261402180bd081a45a44ca8483132d000e41e8017008201740438ebf0f7e39cc03b8985008619541ba917f0006265402a803280bb005c0208613107a024c01884b700ba01dc4c2870f0179017601884b71a3a3562021c017008220f40498ebf00ba1484043804280bb01ac00b805d01263afc3e4877d0f8e1a4c020883d00ee26140578817049a2632057c61301263afc3df8e73008220f400b8077130a168c02e87c70d26095477f917f208241dc4ef880b0986104413c81d480d7005c02e880901263afc3e38693008220f418e80af10062574018806b00ee28b477f898480bb024c75f87bf1ce61f1c349804104aa195441e84f100ba0c7440080af0062002449d898504a628b2057cebf0f921df43e087650eaa24d202ec0170082004c0498ebf0f921df43df8e730f821d943aa883d06021fb402e8031096e34d46b08e43233641d48358ec707d21b5c0d9828701c202ba02ec0170082004c3f680931d7e1efc73987c70d26095432a883d09e2002449d898504a6240a020c83d012613c4020805d0062299c4e4405d812612dc020894f107a0c042788ebf23361f4c1ba87c10f920ffc1f18321050e1d943be906b01c206b41e88391092e126c21e816b0dae02bc4fe87ec808320f4180809300ba3afc3e087bf0f921d543b28e730efa010401884b71e7635847218d35233641d483587d30dae06cc1f483bf050e038440580ae8083005c404894f107a010447b405d802e20244a7883d00ba23e4020803101d602f2020c179008101764a780bd01d600c449080171012195441e809309e200cc2208967057e18e402e89c881d7024c00b84f10c7a3cbc8cd8985015a08a206bc073120902a631e80370ae606c2049c1d311f6003c4bf897d0cfe26144ac82550cf220f405986450f7e39cc3e38693100a262412989828083093c7d1402198da018200bc97f001f008402080a90c12110c22089470c8a1f043c18021001e1cf40ff80ea801f005c00781ff21e202a400b80410c0a0084220860d07160ea4078843f0c1209ac137800f012a229c0fe8471045e19dc33f85ed0bce13940498a2d01ae0da2049c0a90862082c16589811ca2260a007c6450f821e0c049800e81e30104054802107160052074c26b01e209ba054c04108c20084054873d02560102054c6450f821e0c00781ff012714ec1b080bc80a30ebc318400f8126003c028848b008101462e8863d03060e9a007c041004203a4049800f060a120c592867f16522c6458e85c322c5003e0108b250082120c04980e9004219fc02883a7163a01a45948b21057e40f405485a5163a216c01881cd001d03a60108677164902a6220805c81270b7c010c021008302f432287c12262038a010c0170082055c0a0802102ba026c0494021802e448c00b8041028245e40ab80210c8a1f0408c81ff03d2045c528906708c23ffc22280990541024e15f91790c7a057404c8093062246b4074859b07a2118405482b882bb0f5c1ec83f10a0e1e32074c2bf18da42a48d6876108461a02020c157017a008432287c101d2057418a8af309060104576836515f10576010831d0c8a1f0400b878321ee07fc5ca80bd227203a40ae8917090624620aec315004103a632287c10eaa02f448d80e902ae00843c1815d022e0af418a906715d905760ae86450f82055c0108783002e07a418a8041069e21ea0aec31d004103a60108315004219143e080e9022e07a4105815d090625bc0b480e9022e008432287c10a2607a401887bf0c2e10dc0b14169804219143e080e9022e07a4105815712e103a601080e9041605740ab846112e2144c010820b090625bc21880210c8a1efc30b816385961a32074c0170c8a1f04010815702ba058c3c180e882c7026c0b18a511ffd058e04d811703d207fc137415d8c8a1f043aa80bd006241b40ab80210f06005c576834f18f5055e01081410c8a1f0400b853102ae07fc0f4811711d205740b18017057e31b485491ad174a3f2a0b1c531002e00840ab86450f8207fc0ae88e903d2045c6228c7682bb07e489780990431055e00b8b95002e055c0f88c7682af050400b8119054e055c63b8059a2f205b402c83a50b6610741fe41578be2326208cc26b002d03ae87b892c81d343dc48640a99c0a0d741d180ea8083082c4b840218282005c2988169023202a40b1811902d2050400b80e900820eac00481f90cee16c40ae8021013244ba010c191089e196482a802103be3fe476086030196078c17d4041828204640b1816902ae120c0398a27008237820abc14102d204640b186770062289c32287c10eca055c020c0410642458c63b415794e20dcc0ab41638cfe04640b48141002e14c4054d0ff015231da08cc1690c8a) (ReplayFast.packedGroup 6 0xa60018aba804b000c5c1402180062f6a00cc00317cd005e0018acc802b000c4c3401180062f8a007c8cb0175001653f80308007005c0018011002a00140a44003801e000c6a640118006339a002c00319ce01cc019801700e6030c00b801500e6000c0028129012a04bc07f80511299001600a801700e619dc8c98011000a18cc09580e91f6204e4306838b196e422a008c2550c7a148400c40038086005c0c28005002a000c007863d017a00842b881130c8a0afc8bc87c70de2004412a8a79022205bc8b190a903fe23a4379826d052e091c125806700ca00a433f807917ee00944a384830c123ee2014c0071e3a2e646cf81932312195a012c57717ee132c6fb8f651a0d00460128015005214bc2968609002e0084089863d002219fc8bc82bf0b1e0c4437b8a8b1f7100960108113057e16541858321004900a600b80150042044c31e801122f200a401e85b50b6605b40458129129900f62c68014805300542c68017002a0084089863d002219fc10b9179057e00142b8800f0b2a16cc0b68025064240cc1ae8cc3147a132c1ba80d91b790096007833f16dd008600b8005002a18f429080251e41005e02e8e4b000a005431e8017046615ca00bc0151faa0172005c2331fa90016005800f01da001415f8020800b002c002825f12620052002c015002e00f433f8029000a3f0c005863d0aea06fc02e8b9503ba271c10c403d802a149c31b8021006f183c432859100de014a010c00f0016353200bc0150042149c31b860f086219140058017006e01cc020803d00de01ac0c4406f9f761642035c0210016003c03584bd0dcd01ae039800b001e2bea01ec015002e002c32285270c6e183c2188021006e01cc0078041007a129c1888d4c807b1f243be87bf1ce6003c01e40418f921df43df8e730f821d9400780310996125c1c8803d8b6240242ca8fa1181e2f446138c1a806f149c31b860f197e081200bc0151f86008429386370c1e10c432287c10eca002c31e8017088a32fc018803713ca00f404c80ce807b002c00a800f0c7a132c33b85750ab500de13181be802f149c31b860f086219143e4877d0f821d940078073002e026c2a5912f0062132c0838e9701bd005e0078fc30a4e18dc30784310c8a005c0468928802f003c039890b0062132c0998016804300540108527133200da00bc0730f7e39cc3e08765001e005a01bc01500e618f449886808053149c8ac80b7018e112a010c0150042002c0078d4d004e293a010c0150a4e290c51e8028802f242c43f81888017005c01b8487002a3f5400a8017006e149c404800b0426008444f8a4280430084005801f005300542938946801700844048015002e3d64293800b007a01ac4a3400b9012446401b80bd0c8a1f243be87c10eca3324293863d0016120c10887cd031201c4224819b1f720e4401884b31fd2249c55884f48043005400b80370a4e008412d8aa3199244645068319089100860208015002e00dc6648021057e0b0404b8c76804300a400b863d0042392a014c015002e00dc01488090a4e290c01886370c1e10c47ac82ab008201cc05e864509b606240a28bc3236204ec78683c88083005400b8037005201cc7ac8005085a0a5427480b70fbe18f47dc860d09b6005400b8037005201cc29390170b2a18f40a2832106820cfc0108de0807b3b544044029838e051a00bcf59002a18f407280bd006601cc00b86450f8e1f24398877d05fe00a45138a2f081a13e40e880b506c6109414a80311e5e28ca00bc01501ca3d6405e863d05fe00cc32287c10eaa1d040148a2f00e6151c2bb84870dca09d402480451d0228841ec80dd143d005600b863d008202b400b8015008203143f94017802e3e7c00ac06f002a00f402080170026378200ac03d0082005c00a806f00ea002c5cd4075802e01d401e867f0c8a1f043ca8b7d17022ddc8938de101f62e6a03ac015008200f433f801700ea00dc59480310c8a1f043ca8b8116ee27bc5be4075808220240378213042200f403a80171bc101d601e8017008243945cd82bf199e048c08a406f807a005c53a406b8a7a18f42b986971daa279c01b403d80d600f4725406b807a31dc00a8041007a3afc00b82bf0016063a01ec0410cfe000c01e806b002a02f40378ae3023a002c00a8ebf0f7e39cc03a8bd5199a2f4a03acebf0f821d5440f848700d101be00a80751d7e1f1c349830300de2c8450f800b059101d600a8ebf0f8e1a4c5168315164624e45b88ae100170154005406b807a05cc75f87c70d26000c05e807513b601bc4e6403d800600f4035807595422faa035c03d0082004c14080031d7e1efc739806b22fe2e4a035c06b002a0b4401884c9098e32844ef8821135a0a7414c831503ad01ae75f87bf1ce6184c83b8ca0807b010433f803c8083017400b800f16de184c02080150c8a1efc73987c70d260b44007800316d221d45b589df208241dc8bf82990376085438b8329001e34fa020c67f002a005c03a804100d6021c32282bf0f7e39cc0538093006230c40bc832120b6285a053c00f16dd024e3e1800f096e029c6ee8f330126120c5e2839317e9024e5ef8393177d021e00a82bf025901d6007831680d7003c5ad4017802e005463686790311005e33b80730906005400b8037015231b457186450f8e1a4c795806b062a)) (q (ReplayFast.packedGroup 6 0xacc01e8595004a196c3eb87030eaa1ed4167853309ba0232006c00b00e202a4004867f000a000c019851306220acc3da87d700a241dc012400b8012438c1878a9d012a002c018804b06a1002e48a8025064200cc02683110c1a181c30582bf00d600c41c88017189245ac147856501310026005804d0011002e0058009801a0024187400d80a21744340400b8d02059c052804100120094002800300a60034019851300321d9c185803d00160afc04681c90051003625b800912622b0c637916301320e442ca800d1ca6412a00cc393209637c478b805d09062cba00ac0210032024c0414013806a2fe2002c01500c2001400a8121016600cc009803a808701442cc80248077010402880251b1201a410080a308fe0554046401786220c3c0e782b0800b00540908a9d016600cc026800509661a0402b80590a0a09440d0808f019a0c4418783510c1a181c338828f00d60e4402380992142009200acc6d05fe00540908017173209aa00bc015002e00ec13840178156027c00a80170166004c0378121232619e4047842b019a05c404380911c5900ee09080ab0166004c037867900664354020839300a22d740294017816e0cdc135823f051a181c3394015815619e40098121016600cc00a80cb215201bc01d40158426084409080ab232619e405980330026005c05c806f002a147c01d82bf00aa2334248403b85fe0104029839300a210242128e2c802b084404c823718da0bfc00a803b0051005e10881210156027c8c98679002602cc01980a7013208dc63682ff002a005c01d8042814f19e405382bf1c9e27742e040a7855e0bfc00a8235084a021c7868130802f0bfc0008099014e145c01d86d3002d02be21a808c813f02cc009809f0cf200cc09080bb01620e4c05f80cb01720fcc057809922ce3c340438cb11c8a01e472640b1816600cc05d83931f4a004c04f8679024202c403e8095011e10ac0438e4502aa02344538ef4816302ec0598013013e19e409080b5016102ee0098040816b31b417f40b1884a0f02055c04d23460016026806d000a00c4040860906aa02aa057c4b309c202bc2cb8050815f145c7cd806881571f342a1406d809a01b2052c67b001226dc33b8a9d0136053c63589550dee32646048c748147398c3a39040813f0fdc03740919c6212546b640899ec21564216407780ee38ca041c4350a6901ee1c780bc80f30e0c05e4077870a02f203ac40d017901ce249845080df124c1db4031895600c2036c4ad006101ae257803080b3134c018405789aa00c2026c1790061012e2268030807301f40b740239f86022200fc3ff00d9002e33b867f015d002633b8009001619fc05a400b8012120c33f8677001624c404c801f22f20ccc15f831100ae059c0018511004609b413782a7135207fc0f3858f07220ebc0188073093623c43b340238012002c00f82bf06220cc4199917902de012c3fd8267009a00e40be81350c02102c0f980230bbe451c00a4039801219dc005801f22f205bc02582bf00ae0cc4199916e803f19fc0048677001615647b0803900b201ac53c8399003e0eca035c57b0095007e7b0801f08863bd404f4059801219dc2ac800b029e09bc2ce860b061216443fc80b11371002e00580590732020403c806480170a9c84a40098cee00240328a79001224c404c800b1e26000c288826b054a43c433f8321022216746ea81cb00d50026005826b04de020c15282a721e2002433f803300ee000c33b806f012200c48bb807506663f340b3808d00820e4c03d4075806216742ac82ff035213ac03a80aa812302442ce8dd50612073c41c406f8cee002c13582a5054e43c433f806f0122167401c860d061225542584091995201940e280a480df19fc33b8073001200cc005826b09ca45dc2f385ed06d101ae15982bf01220092005c677001500fe20280bc8017002433f832100d6002c01289310132000c28881ff0c36010401f836b0a7201943c08a791ce601bc32e406b80ee019403581791d4a093c10c406b801207fc0198077000600c40358167011a010421a869480d701940358311014602540ce40a380ee0b1410c4091806201cc03880a91d710026004867f00d601940908c75224643fc0d485f1017501ae0e0809100d619dc6ea406b8382024415282a7012e45e40668335064219fc079806b057e45e40f38931103221945088603196d01ae0908003006602bc06081b9004a014c07180410316034c051806a81230584048815f020103060bf8222817701e408190628123057c0e0867f01ea079405d81210122053c1358035032e3f9a048c1c10cfe03d40f280bb0cee048487e837708462d7c62080cd06860f6c16880910b1e02ba048c0751bf238647118e1f191a09ec0a8815901b6351c68f80fd012102ee0e0867f01ea079433b831322463c7a05ac065015f120c0578097001213944aa8c6a815f120c06480030082014c0348033017a0d8407c8663006102b661080308007000c5b640a980060ab2053c00302f502660018b74812f000c5724093800629a2046c0031671022e001888a810f000c16d4075800613da039c00303f501c600189aa80df000c5ee406b80062bd2033c003221501960018cec80bb000c5f9405380062d8a028c00316fd010e0018abe8083000c593403d800628c2019c00316f5) (q (ReplayFast.packedGroup 6 0x252c08d8a8c800300440188009104e001c0fb8001101a289a000c15f02a6009c0018011000a002c4c281370aae000401e91331d8246c46bf8f0d0459003e001801100620024413815b0032010c5b54009809a0092003c0030032057c0ad800700fe01f40408cdf07820f4c3fb4007804a054c00880050012002c026800680173ca43fe828b0079002600280370de6003a003c04501aa00444c2802502be056c0a98007000a0b446d58d171b0a33c46a2834b2021001e0088985008a057c0ad8153000e09c40204007800a0b446868d411b6e35e407e81ab07c609ec1244003804e001400180070062001401b815302be01140ad81db00120afc0a1803b05ee0bd409f909301424504015802f01de01cc09e800b17820214188400b84d2004401f4009808a056c0af82d2800f001401b80090016054c74588cb03b6001c17884a12361002e00180048013001402480038046000a003c005027e43642c940058022009c011800b000a00740068013000e1f7c0a5810d003e0224848831112d63852003c01d000d00160058005051e007c2e34005801a00740058017006a00142a980091f2e1f7c0804009a2aa183c063810d029500160058151029a0034848801d033e001400a8006800b002c00b8035003e00c400e802b003600b4086810f00be183c28f8e210012001200bc017001500760a9800b807200cc008801d001a25f400c804b001610940128b6104022c72025c04b16c1002e4fb809b0046002c009404b8556085c16e89c31b5500e601c803101c500e6019800d0072008c008898500ea00943ef802700d2007c4c486eb097a38da01cc0110046012c03a8025026e229413f80388097004400c804b16d500e664a91471c0209145d98db4806700340088039006625f201cc00d003e00cc4c28075004a022413f823b00460034452804f000238546a78c951c02438414181b701b61bb2019c00d009e00e4019823a809f0074023c15b02be01140d2403f884a009401f805b13d601d44f6401d8062007201cc023002500ce05b80cb085a040200ec0111b2e00340238cd90022013c019801d02b6013401288a5007209fc11d4039a28e1de401c810a809b01d4657401d808e00340278033003a0134000802500ea20545134033806a147c01981091a4d013e0238019022e003400e8001009a009403a8a27165e046c489404d801a00442c4894502c90076006823b047202dc5d0801d18f9011e66c8023008e2884514804b83ee3882023c00d0022008c5278047026e045c0b285890201011e071831d0e120ad4488404383ee347a002c005191501061a5820880170874005403f807e08045b040098a3607dc19140038012000a01ed197000500ee8a980028073192400140378c5a000a01ac629000500ce2b480028063123400140298ca2000a013c48900050096001864d1c65008e3268002804307dc03d90690e5d007e33a80028033376c0014017847608e4063802b029500563ef85890af9001e0038e28802738a48a388a5000d004633d8002801b19f4001c00300c9002e684884280130bf4068400780ee3252002ce0d00f2383a001c09700ce001c63680090aee001c33b800b066e000c04d8665000a013418491230a962e646cf800c800b00140018c75000e002c19b808b15f9003604e83d4800b000c04d81a3017e04a41a883a107ad000e003800b0cd6001c33c8007001200f433b8005001a000c026803100da012c0408351049e1a3c1444003800601041c9805100a6038c21a836b0f3a1d0c3bf875710220b3422d400d800a000c004803d090602b40068053096a01a2006c5130052010403482b50726189438a400b800a0c2c0c68a9b1e5a001c33c830b0c16181c306830f009a05c4002800b0cee22c46218e891fae0692005c67701960a3433982ff03de157404c856f0f5d00260038677000a09540c2803321a20494636804f02ee15bc17f80011bd233f413e81ed1f6a1d4c64a4007801219fc54e800b02e205d40068309002200cc00c8013066200e41368e8919aa29cc0038637004e00da009ca9d1baa3d3c0094011801600240068321009a05c40b38005000600446ea9123002e005423f80a900820e4c012859920ee3b8476940158a26005200bc0090cfe0142008c577001600341848009009a05c433f8a9d0662005c23f8639004600840088435003d008e33f809b2246152c3658b9901390086004801708fe00140018513001601340b38015802a16640208393201a023200bc069001a0c84005804d02ce453c012400d8012005c23f800b009a0034004801708fe002c02681670cfe0014001830b1536183415982bf01523d0c0108033065a0062010c5130f1e1d9c73c8040802f005c185401f800a000c289800b009a05c40b38009153a19fc0468043060e403402083910ec2418a00bc00b009a02bc004800b009a059c33f80170ece007c01981270722409c071401f8f561d9c73c804122460a5c0288043093a007c2ec4017800a00f415f8003004200cc289801680431dfc3828009000a00f4159800b02e219fc001801903fe0b3c08b9085013207848e1802280332a741a9826e802f00944f180288017002c187400d886e01a2005c009091600240f08321001209440cf81171f920c441638487015200140058a9d000601c4006831117f2) (ReplayFast.packedGroup 1 0xa400f800d0046034402380030032293c00083ff0062018c0108c888003000c00c801100620024413800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31708 : (runProg 6 (evenMask 217) (s31708,get4 s31708 0) p31708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h76 h84 h85 h90 h96 h98 h99 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s31708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4125 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,Z5302,Z868,Z868⟩,⟨Z2035,Z5820,Z2035,Z2035⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7695 u28 28) u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4455 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2271 108),(R Z6831 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u1 Z398 1),(R Z4916 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u128 Z2488 128),(R (R Z7009 u98 98) u99 99),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3563⟩,⟨⟨Z647,(R (R (R Z5122 u32 32) u84 84) u96 96),Z647,Z647⟩,⟨Z1819,(R (R Z5651 u32 32) u96 96),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7418,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4201 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R (R (R Z5342 u32 32) u90 90) u96 96),Z919,Z919⟩,⟨Z2071,Z6718,Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R Z4498 u100 100),Z296,Z296⟩,⟨Z1205,(R Z5416 u90 90),Z1205,Z1205⟩,⟨Z2332,(R Z6858 u98 98),Z2332,Z2332⟩,Z3355⟩,⟨⟨(R Z462 u12 12),(R (R Z4981 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R (R Z5603 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5184 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1898,(R Z5684 u100 100),Z1898,Z1898⟩,⟨Z2832,(R Z7467 u98 98),Z2832,Z2832⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R (R Z5360 u90 90) u100 100),Z973,Z973⟩,⟨(R u121 Z2115 121),Z6745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7800 u98 98) u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4587,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5479,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2409,Z6886,Z2409,Z2409⟩,Z3413⟩,⟨⟨(R u76 Z523 76),Z5029,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1603 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7205 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3672⟩,⟨⟨(R u71 Z739 71),Z5214,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,Z5714,Z1928,Z1928⟩,⟨Z2868,(R Z7578 u28 28),Z2868,Z2868⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5380 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6795,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u128 Z3242 128),(R Z7846 u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4654,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R (R Z5517 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2444,(R Z6925 u99 99),Z2444,Z2444⟩,Z3472⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5081 u84 84) u90 90),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1724,(R (R Z5635 u32 32) u96 96),Z1724,Z1724⟩,⟨(R Z2663 u99 99),(R Z7297 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3722⟩,⟨⟨(R u76 Z797 76),(R (R Z5246 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1986 7),Z5777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,(R (R Z7636 u85 85) u99 99),Z2910,Z2910⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4142 u84 84) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5318 u90 90),Z877,Z877⟩,⟨Z2044,Z5834,Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7713 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R (R Z4463 u32 32) u96 96),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5401 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6837 u52 52),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),Z4936,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1485,Z1485⟩,⟨(R u108 Z2498 108),(R Z7058 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3569⟩,⟨⟨Z654,(R (R (R Z5126 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5656 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2757,(R Z7437 u99 99),Z2757,Z2757⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4206 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R (R (R Z5346 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R Z2079 u100 100),(R Z6724 u99 99),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3046 121),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4509 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5432 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6863 u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u76 Z477 76),(R (R Z4985 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1574 u32 32),(R (R Z5607 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),(R Z7136 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5191 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1903,(R Z5691 u100 100),Z1903,Z1903⟩,⟨Z2843,(R (R Z7502 u28 28) u85 85),Z2843,Z2843⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4369 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5364 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2123 121),(R Z6756 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3105 108),(R (R Z7810 u52 52) u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4607,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u90 90),Z5501,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2417,Z6890,Z2417,Z2417⟩,Z3425⟩,⟨⟨Z538,Z5041,Z538,Z538⟩,⟨(R u1 Z1663 1),(R (R Z5623 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R (R Z7250 u28 28) u99 99),Z2632,Z2632⟩,Z3689⟩,⟨⟨(R u71 Z746 71),Z5229,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5729,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2874,(R Z7591 u28 28),Z2874,Z2874⟩,Z3863⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4436 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5384 u90 90),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2206,(R Z6810 u98 98),Z2206,Z2206⟩,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z5531 u100 100),Z1375,Z1375⟩,⟨Z2450,(R Z6961 u28 28),Z2450,Z2450⟩,Z3501⟩,⟨⟨Z609,(R (R Z5087 u84 84) u90 90),Z609,Z609⟩,⟨Z1728,(R (R Z5639 u32 32) u96 96),Z1728,Z1728⟩,⟨Z2694,(R Z7340 u85 85),Z2694,Z2694⟩,Z3738⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,(R (R (R Z7650 u28 28) u52 52) u85 85),Z2914,Z2914⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4162 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5325 u90 90),Z897,Z897⟩,⟨Z2050,Z5845,Z2050,Z2050⟩,⟨Z3018,(R Z7736 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4471 u100 100),Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z5407 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6843 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R (R Z4953 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7099 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩,⟨⟨(R u30 Z664 30),(R Z5147 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1871,(R Z5665 u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7448 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R (R Z5350 u32 32) u90 90) u96 96),Z958,Z958⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,⟨(R u121 Z3056 121),(R Z7760 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4526,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2347 u125 125),Z6869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3380⟩,⟨⟨(R Z491 u90 90),(R (R Z4989 u32 32) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1590,(R (R Z5611 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2560,(R Z7152 u99 99),Z2560,Z2560⟩,Z3656⟩,⟨⟨(R u7 Z716 7),(R Z5200 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,(R Z5699 u100 100),Z1914,Z1914⟩,⟨Z2852,(R (R Z7523 u28 28) u98 98),Z2852,Z2852⟩,Z3831⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4380,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1046,(R Z5370 u90 90),Z1046,Z1046⟩,⟨Z2131,(R Z6771 u98 98),Z2131,Z2131⟩,⟨(R u128 (R u108 Z3116 108) 128),(R (R Z7821 u52 52) u99 99),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4619,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1341,Z1341⟩,⟨Z2428,(R Z6894 u99 99),Z2428,Z2428⟩,Z3441⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5061 u84 84) u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u1 Z1675 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z7256 u28 28),Z2640,Z2640⟩,Z3696⟩,⟨⟨Z758,(R (R Z5238 u32 32) u96 96),Z758,Z758⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5742,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2878,(R Z7596 u28 28),Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4442 u32 32) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5389 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2212 u44 44),Z6815,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3257⟩,⟨⟨(R u71 Z367 71),Z4702,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩,Z3512⟩,⟨⟨Z628,(R Z5111 u84 84),Z628,Z628⟩,⟨Z1736,(R (R Z5643 u32 32) u96 96),Z1736,Z1736⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7360 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3756⟩,⟨⟨(R u1 Z827 1),Z5285,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2007 71),Z5799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 Z2924 128),(R (R (R Z7671 u52 52) u85 85) u99 99),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4176 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5336 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2055,Z5852,Z2055,Z2055⟩,⟨(R u57 Z3022 57),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,(R Z4485 u100 100),Z292,Z292⟩,⟨Z1189,(R Z5411 u90 90),Z1189,Z1189⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6848 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3341⟩,⟨⟨Z450,Z4970,Z450,Z450⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5599 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2522 57),(R Z7120 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩,⟨⟨Z683,(R Z5172 u84 84),Z683,Z683⟩,⟨Z1888,(R Z5673 u100 100),Z1888,Z1888⟩,⟨Z2827,(R (R Z7461 u98 98) u99 99),Z2827,Z2827⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4317 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z5354 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2097 57),(R Z6738 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),(R Z7767 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4555,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5440 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2405,(R Z6881 u52 52),Z2405,Z2405⟩,Z3386⟩,⟨⟨(R Z514 u12 12),Z5018,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1595,(R (R Z5615 u32 32) u96 96),Z1595,Z1595⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7157 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u7 Z723 7),(R Z5205 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1922,(R Z5705 u100 100),Z1922,Z1922⟩,⟨Z2863,(R (R Z7539 u98 98) u99 99),Z2863,Z2863⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5374 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6786 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7830 u52 52) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4635,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),(R (R Z5513 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2438,(R Z6899 u52 52),Z2438,Z2438⟩,Z3447⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5072 u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5631 u32 32) u96 96),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2648,(R Z7273 u99 99),Z2648,Z2648⟩,Z3712⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5242 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5751,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7613 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4448 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5393 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2222 108),(R (R Z6822 u85 85) u99 99),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z386,(R (R Z4905 u84 84) u90 90),Z386,Z386⟩,⟨Z1392,Z5565,Z1392,Z1392⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6995 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z635,(R (R (R Z5118 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨Z1787,(R (R Z5647 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2731,(R Z7401 u28 28),Z2731,Z2731⟩,Z3760⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),Z5813,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R (R Z7689 u28 28) u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z871,Z5308,Z871,Z871⟩,⟨Z2036,Z5821,Z2036,Z2036⟩,⟨(R u121 Z2955 121),(R (R Z7705 u98 98) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4456 u32 32) u96 96),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5398 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6832 u99 99),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3317⟩,⟨⟨(R u1 Z402 1),(R Z4917 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1449 30),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2489,(R Z7017 u99 99),Z2489,Z2489⟩,Z3564⟩,⟨⟨Z651,(R (R (R Z5123 u32 32) u84 84) u96 96),Z651,Z651⟩,⟨Z1822,(R (R Z5652 u32 32) u96 96),Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7427 u85 85) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4202 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R (R Z5343 u32 32) u90 90) u96 96),Z924,Z924⟩,⟨Z2072,Z6720,Z2072,Z2072⟩,⟨(R u57 Z3033 57),(R (R Z7747 u28 28) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4499 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u32 32),(R Z5417 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2334,(R Z6860 u98 98),Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u76 Z467 76),(R (R Z4982 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1566,(R (R Z5604 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z7132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5186 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1899,(R Z5685 u100 100),Z1899,Z1899⟩,⟨Z2833,(R Z7469 u99 99),Z2833,Z2833⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R (R Z5361 u90 90) u100 100),Z976,Z976⟩,⟨(R u121 Z2117 121),(R Z6746 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7801 u52 52) u98 98) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5480,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,Z3415⟩,⟨⟨(R u76 Z525 76),Z5035,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1604 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7217 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3674⟩,⟨⟨(R u71 Z740 71),Z5215,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨Z2869,(R Z7588 u28 28),Z2869,Z2869⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z4432 u32 32) u96 96),Z141,Z141⟩,⟨Z1088,(R Z5381 u90 90),Z1088,Z1088⟩,⟨Z2189,(R Z6796 u28 28),Z2189,Z2189⟩,⟨(R u128 Z3243 128),Z7847,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4659,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R (R Z5518 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2446,(R Z6936 u28 28),Z2446,Z2446⟩,Z3475⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5083 u84 84) u90 90),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1725,(R (R Z5636 u32 32) u96 96),Z1725,Z1725⟩,⟨(R Z2664 u99 99),(R Z7300 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3733⟩,⟨⟨Z799,(R Z5250 u100 100),Z799,Z799⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,(R (R (R Z7644 u28 28) u85 85) u98 98),Z2911,Z2911⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4145 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R Z5319 u90 90),Z879,Z879⟩,⟨Z2045,Z5836,Z2045,Z2045⟩,⟨(R u121 Z2962 121),(R (R Z7716 u52 52) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,(R (R Z4464 u32 32) u96 96),Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z5402 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6839 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7072 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3570⟩,⟨⟨(R u30 Z655 30),(R Z5140 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5659 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7444 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4260 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R (R Z5347 u32 32) u90 90) u96 96),Z940,Z940⟩,⟨Z2080,Z6728,Z2080,Z2080⟩,⟨(R u121 Z3047 121),(R (R Z7753 u28 28) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4510 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5433 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6864 u99 99),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R (R Z4986 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1577 u32 32),(R (R Z5608 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2548 121),(R (R Z7145 u98 98) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5193 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,(R Z5692 u100 100),Z1905,Z1905⟩,⟨Z2848,(R Z7512 u28 28),Z2848,Z2848⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4371 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5365 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2125 121),(R Z6757 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3107 108),(R Z7811 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z332 71),Z4610,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1293 30),Z5502,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2420,(R Z6891 u28 28),Z2420,Z2420⟩,Z3427⟩,⟨⟨Z545,Z5044,Z545,Z545⟩,⟨(R u1 Z1666 1),(R (R Z5624 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z7252 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5730,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2875,(R Z7592 u28 28),Z2875,Z2875⟩,Z3864⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4437 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5386 u90 90),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨Z2207,(R Z6811 u99 99),Z2207,Z2207⟩,(R u128 Z3247 128)⟩,⟨⟨(R u71 Z364 71),Z4670,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,Z5541,Z1378,Z1378⟩,⟨Z2451,(R (R Z6972 u28 28) u85 85),Z2451,Z2451⟩,Z3503⟩,⟨⟨Z620,(R (R (R Z5089 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨Z1729,(R (R Z5640 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2697,(R (R Z7354 u28 28) u98 98),Z2697,Z2697⟩,Z3739⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z2921 128),(R (R Z7651 u28 28) u85 85),(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4166 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5326 u90 90),Z909,Z909⟩,⟨Z2052,Z5849,Z2052,Z2052⟩,⟨(R u57 Z3019 57),(R Z7738 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R Z4474 u100 100),Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5408 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6845 u28 28),Z2295,Z2295⟩,Z3335⟩,⟨⟨(R u65 Z431 65),Z4959,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R (R Z5596 u32 32) u96 96) u100 100),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7100 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u30 Z666 30),(R Z5149 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1879,(R Z5669 u100 100),Z1879,Z1879⟩,⟨(R (R Z2771 u85 85) u125 125),(R (R Z7451 u28 28) u52 52),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,Z3801⟩⟩,⟨⟨⟨Z35,(R (R (R Z4264 u32 32) u90 90) u96 96),Z35,Z35⟩,⟨Z961,(R (R (R Z5351 u32 32) u90 90) u96 96),Z961,Z961⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),(R (R Z7761 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4527,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5437 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2401,(R Z6872 u52 52),Z2401,Z2401⟩,Z3382⟩,⟨⟨Z493,(R (R Z4990 u32 32) u96 96),Z493,Z493⟩,⟨Z1591,(R (R Z5612 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2570,(R Z7153 u99 99),Z2570,Z2570⟩,Z3658⟩,⟨⟨(R u7 Z719 7),(R Z5201 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,(R Z5701 u100 100),Z1919,Z1919⟩,⟨Z2854,(R (R Z7524 u28 28) u99 99),Z2854,Z2854⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4412,Z88,Z88⟩,⟨Z1049,(R Z5371 u90 90),Z1049,Z1049⟩,⟨Z2136,(R Z6772 u99 99),Z2136,Z2136⟩,⟨(R u108 Z3117 108),(R Z7822 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z336 7),Z4622,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R (R Z5510 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,Z3443⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5063 u84 84),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1680,(R (R Z5628 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2643,(R (R Z7265 u98 98) u99 99),Z2643,Z2643⟩,Z3707⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5239 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5744,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2888,(R (R Z7605 u98 98) u99 99),Z2888,Z2888⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R (R Z4443 u32 32) u96 96),Z194,Z194⟩,⟨Z1129,(R Z5390 u90 90),Z1129,Z1129⟩,⟨(R u108 Z2216 108),(R Z6816 u52 52),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z368 71),Z4711,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,Z5555,Z1389,Z1389⟩,⟨Z2463,(R Z6985 u99 99),Z2463,Z2463⟩,Z3517⟩,⟨⟨Z629,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),Z629,Z629⟩,⟨Z1767,(R (R Z5644 u32 32) u96 96),Z1767,Z1767⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7361 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3757⟩,⟨⟨(R u65 Z840 65),Z5288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),Z5800,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2927 u118 118),(R (R Z7672 u85 85) u99 99),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4182 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5339 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2058,Z5861,Z2058,Z2058⟩,⟨(R u57 Z3029 57),(R (R Z7742 u28 28) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z293,(R Z4486 u100 100),Z293,Z293⟩,⟨Z1195,(R Z5412 u90 90),Z1195,Z1195⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6849 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3351⟩,⟨⟨Z459,Z4975,Z459,Z459⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5600 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2524 57),(R Z7121 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3620⟩,⟨⟨Z689,(R Z5176 u84 84),Z689,Z689⟩,⟨Z1893,(R Z5678 u100 100),Z1893,Z1893⟩,⟨Z2828,(R Z7463 u98 98),Z2828,Z2828⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4319 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5355 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2099 57),(R Z6740 u98 98),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3069,(R (R Z7768 u28 28) u52 52),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z324 71),Z4559,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2406,(R Z6883 u52 52),Z2406,Z2406⟩,Z3388⟩,⟨⟨(R Z515 u12 12),Z5021,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1600 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7164,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3668⟩,⟨⟨(R u7 Z725 7),(R Z5207 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1923,(R Z5706 u100 100),Z1923,Z1923⟩,⟨Z2864,(R Z7547 u99 99),Z2864,Z2864⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4425 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5375 u90 90),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),Z6787,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7831 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4639,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5514 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2439,Z6900,Z2439,Z2439⟩,Z3469⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1714,(R (R Z5632 u32 32) u96 96),Z1714,Z1714⟩,⟨(R Z2660 u99 99),(R Z7275 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3713⟩,⟨⟨(R u76 Z785 76),(R (R Z5243 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7616 u52 52) u99 99),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4450 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5394 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2225 108),(R Z6823 u85 85),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z387,(R (R (R Z4908 u32 32) u84 84) u96 96),Z387,Z387⟩,⟨Z1393,Z5576,Z1393,Z1393⟩,⟨(R u108 Z2485 108),(R Z6996 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3545⟩,⟨⟨Z641,(R (R (R Z5119 u32 32) u84 84) u96 96),Z641,Z641⟩,⟨Z1788,(R (R Z5648 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2732,(R Z7413 u28 28),Z2732,Z2732⟩,Z3761⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z5815,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R (R Z7690 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,Z5309,Z873,Z873⟩,⟨Z2041,Z5827,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z7707 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R (R Z4458 u32 32) u96 96),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5399 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2274 108),Z6833,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R Z4920 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1458,Z1458⟩,⟨(R u128 Z2490 128),(R (R Z7020 u52 52) u99 99),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3566⟩,⟨⟨Z652,(R (R (R Z5124 u32 32) u84 84) u96 96),Z652,Z652⟩,⟨Z1825,(R Z5653 u100 100),Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7434 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4203 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5344 u32 32) u90 90) u96 96),Z926,Z926⟩,⟨(R Z2077 u100 100),(R Z6721 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3034 57),(R (R Z7749 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4500 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,(R (R Z5418 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2336,(R (R Z6861 u52 52) u98 98),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u76 Z470 76),(R (R Z4983 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1571,(R (R Z5605 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u121 Z2542 121),(R Z7134 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5187 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1900,(R Z5686 u100 100),Z1900,Z1900⟩,⟨Z2836,(R (R Z7472 u52 52) u99 99),Z2836,Z2836⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5362 u90 90) u100 100),Z982,Z982⟩,⟨(R u121 Z2119 121),Z6747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7803 u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4595,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z6888,Z2413,Z2413⟩,Z3422⟩,⟨⟨(R u76 Z529 76),Z5037,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1605,(R (R Z5621 u32 32) u96 96),Z1605,Z1605⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7238 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3675⟩,⟨⟨(R u71 Z742 71),Z5218,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨Z2872,(R (R Z7589 u28 28) u98 98),Z2872,Z2872⟩,Z3861⟩⟩,⟨⟨⟨Z157,(R (R Z4434 u32 32) u96 96),Z157,Z157⟩,⟨(R u30 Z1090 30),(R Z5382 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2200,Z6807,Z2200,Z2200⟩,⟨(R u128 Z3244 128),(R Z7848 u52 52),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4662,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5519 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2448,(R Z6939 u99 99),Z2448,Z2448⟩,Z3498⟩,⟨⟨(R u76 Z593 76),(R (R Z5084 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1726,(R (R Z5637 u32 32) u96 96),Z1726,Z1726⟩,⟨(R Z2665 u99 99),(R Z7322 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3735⟩,⟨⟨(R Z808 u96 96),(R Z5251 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1990 7),Z5787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2912 128),(R (R (R Z7645 u28 28) u85 85) u99 99),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R Z3923 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4150 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5320 u90 90),Z882,Z882⟩,⟨Z2047,Z5837,Z2047,Z2047⟩,⟨(R u121 Z2963 121),(R (R Z7733 u28 28) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z286,(R (R Z4466 u32 32) u96 96),Z286,Z286⟩,⟨(R u71 Z1165 71),(R Z5405 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z6840 u28 28) u98 98),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3327⟩,⟨⟨(R u65 Z427 65),(R Z4948 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u128 Z2500 128),(R Z7085 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3572⟩,⟨⟨Z657,(R Z5144 u84 84),Z657,Z657⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5661 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R Z7445 u28 28) u98 98),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R (R Z5348 u32 32) u90 90) u96 96),Z943,Z943⟩,⟨(R Z2081 u100 100),(R Z6729 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3048 121),(R Z7754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4511 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1231 u84 84),(R (R Z5434 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6866 u99 99),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3376⟩,⟨⟨(R u76 Z481 76),(R (R Z4987 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1578 u32 32),(R (R Z5609 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2550 121),(R Z7147 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1908,(R Z5696 u100 100),Z1908,Z1908⟩,⟨Z2850,(R Z7515 u99 99),Z2850,Z2850⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4374 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5366 u90 90),Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z6759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7818 u99 99),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1305 30),Z5506,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2423,Z6892,Z2423,Z2423⟩,Z3428⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5046,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u1 Z1672 1),(R (R Z5625 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z7254 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R (R Z5236 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5736,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2876,(R Z7594 u28 28),Z2876,Z2876⟩,Z3866⟩⟩,⟨⟨⟨Z164,(R (R Z4439 u32 32) u96 96),Z164,Z164⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5387 u90 90),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨Z2208,Z6812,Z2208,Z2208⟩,Z3254⟩,⟨⟨(R u71 Z365 71),Z4671,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,Z5547,Z1379,Z1379⟩,⟨Z2452,(R (R Z6975 u85 85) u99 99),Z2452,Z2452⟩,Z3505⟩,⟨⟨Z621,(R (R (R Z5102 u32 32) u84 84) u96 96),Z621,Z621⟩,⟨Z1734,(R (R Z5641 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2703,(R Z7357 u28 28),Z2703,Z2703⟩,Z3750⟩,⟨⟨(R u1 Z823 1),Z5265,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z5794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z2922 128),(R (R Z7667 u85 85) u99 99),(R u128 Z2922 128),(R u128 Z2922 128)⟩,(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2053,Z5850,Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R Z4478 u100 100),Z290,Z290⟩,⟨(R Z1177 u85 85),(R Z5409 u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2310,(R (R Z6846 u28 28) u52 52),Z2310,Z2310⟩,Z3337⟩,⟨⟨Z436,(R (R Z4966 u32 32) u96 96),Z436,Z436⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2515 57),Z7106,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨(R u30 Z669 30),(R Z5153 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1883,(R Z5670 u100 100),Z1883,Z1883⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4266 u90 90) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5352 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),Z6735,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),(R Z7762 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4539,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z6875,Z2402,Z2402⟩,Z3384⟩,⟨⟨Z506,(R Z4997 u100 100),Z506,Z506⟩,⟨Z1592,(R (R Z5613 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7155 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5202 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1920,(R Z5702 u100 100),Z1920,Z1920⟩,⟨Z2855,(R (R Z7529 u28 28) u52 52),Z2855,Z2855⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5372 u90 90),Z1076,Z1076⟩,⟨Z2145,(R Z6783 u28 28),Z2145,Z2145⟩,⟨Z3211,(R Z7824 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5511 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2431,Z6896,Z2431,Z2431⟩,Z3445⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5066 u84 84),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1703 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z7267 u98 98),Z2644,Z2644⟩,Z3708⟩,⟨⟨(R Z780 u12 12),(R (R Z5240 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5747,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7607 u98 98),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4445 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5391 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2219 108),Z6817,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u71 Z369 71),Z4727,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,Z5556,Z1390,Z1390⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6993 u28 28) u98 98),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3519⟩,⟨⟨Z631,(R (R (R Z5116 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1770,(R (R Z5645 u32 32) u96 96),Z1770,Z1770⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z7370 u98 98) u99 99),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3758⟩,⟨⟨(R u65 Z845 65),Z5289,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),Z5803,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7675 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4185 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2059,Z5871,Z2059,Z2059⟩,⟨(R u57 Z3030 57),(R (R Z7743 u28 28) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R Z4487 u100 100),Z294,Z294⟩,⟨Z1201,(R Z5413 u90 90),Z1201,Z1201⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6856 u98 98) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3352⟩,⟨⟨Z460,(R (R (R Z4979 u32 32) u96 96) u100 100),Z460,Z460⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5601 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2525 57),(R Z7128 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3627⟩,⟨⟨(R Z699 u94 94),(R Z5182 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1894,(R Z5679 u100 100),Z1894,Z1894⟩,⟨Z2829,(R Z7465 u98 98),Z2829,Z2829⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5356 u90 90) u100 100),Z969,Z969⟩,⟨(R u57 Z2102 57),(R Z6741 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,(R (R Z7769 u98 98) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4570,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),(R (R Z5442 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,Z3390⟩,⟨⟨(R Z518 u12 12),Z5022,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1601 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2590,(R Z7195 u99 99),Z2590,Z2590⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R (R Z5209 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1924,(R Z5707 u100 100),Z1924,Z1924⟩,⟨Z2865,(R Z7564 u52 52),Z2865,Z2865⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4427 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5378 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6788,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7832 u52 52) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4647,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5515 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2440,(R Z6920 u85 85),Z2440,Z2440⟩,Z3470⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5077 u84 84) u90 90),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1715,(R (R Z5633 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2661,(R (R Z7276 u52 52) u99 99),Z2661,Z2661⟩,Z3716⟩,⟨⟨Z788,(R (R Z5244 u32 32) u96 96),Z788,Z788⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7630 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4451 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5395 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),(R Z6824 u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u1 Z389 1),(R Z4910 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),Z5584,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R (R Z6999 u28 28) u52 52),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3547⟩,⟨⟨Z644,(R (R (R Z5120 u32 32) u84 84) u96 96),Z644,Z644⟩,⟨Z1790,(R (R Z5649 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2735,(R Z7415 u98 98),Z2735,Z2735⟩,Z3762⟩,⟨⟨(R Z859 u85 85),Z5296,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z2024 u99 99),Z5816,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2946 57),(R Z7692 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R (R (R Z5314 u32 32) u90 90) u96 96),Z875,Z875⟩,⟨Z2042,Z5830,Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R (R Z7710 u52 52) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R (R Z4459 u32 32) u96 96),Z269,Z269⟩,⟨(R u7 Z1149 7),(R Z5400 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6834,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R Z4924 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7034 u52 52),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3568⟩,⟨⟨Z653,(R (R (R Z5125 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7436 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4204 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R (R (R Z5345 u32 32) u90 90) u96 96),Z928,Z928⟩,⟨(R Z2078 u100 100),(R Z6723 u98 98),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3045 121),(R (R Z7751 u28 28) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4506 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1224,Z1224⟩,⟨Z2339,(R Z6862 u98 98),Z2339,Z2339⟩,Z3372⟩,⟨⟨Z473,(R (R Z4984 u32 32) u96 96),Z473,Z473⟩,⟨Z1572,(R (R Z5606 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u121 Z2544 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨Z705,(R Z5189 u84 84),Z705,Z705⟩,⟨Z1902,(R Z5688 u100 100),Z1902,Z1902⟩,⟨Z2842,(R Z7491 u28 28),Z2842,Z2842⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4366,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5363 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2121 121),(R Z6754 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z7809 u98 98),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4602,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z5498,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,(R Z6889 u85 85),Z2415,Z2415⟩,Z3424⟩,⟨⟨Z535,Z5039,Z535,Z535⟩,⟨Z1659,(R (R Z5622 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2613,(R (R Z7249 u28 28) u98 98),Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u71 Z745 71),(R (R Z5222 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5723,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2873,(R (R Z7590 u28 28) u99 99),Z2873,Z2873⟩,Z3862⟩⟩,⟨⟨⟨Z160,(R (R Z4435 u32 32) u96 96),Z160,Z160⟩,⟨Z1114,(R Z5383 u90 90),Z1114,Z1114⟩,⟨Z2202,(R Z6808 u28 28),Z2202,Z2202⟩,⟨(R u128 Z3245 128),(R Z7852 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4663,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,(R (R Z5520 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2449,(R Z6949 u28 28),Z2449,Z2449⟩,Z3500⟩,⟨⟨Z599,(R (R Z5085 u84 84) u90 90),Z599,Z599⟩,⟨Z1727,(R (R Z5638 u32 32) u96 96),Z1727,Z1727⟩,⟨Z2693,(R Z7338 u85 85),Z2693,Z2693⟩,Z3737⟩,⟨⟨Z811,(R Z5256 u100 100),Z811,Z811⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z2913 128),(R (R Z7649 u28 28) u85 85),(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z5323 u90 90),Z883,Z883⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7734 u28 28) u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4467 u32 32) u96 96),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5406 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6841 u28 28) u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3328⟩,⟨⟨(R u65 Z428 65),(R Z4951 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,Z3579⟩,⟨⟨Z663,(R Z5146 u84 84),Z663,Z663⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5662 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R Z7446 u28 28) u99 99),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R (R (R Z5349 u32 32) u90 90) u96 96),Z954,Z954⟩,⟨(R Z2082 u100 100),Z6730,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3055 121),(R (R Z7757 u28 28) u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4523,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5435 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6867 u52 52) u99 99),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3378⟩,⟨⟨Z484,(R (R Z4988 u32 32) u96 96),Z484,Z484⟩,⟨Z1579,(R (R Z5610 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u121 Z2551 121),(R (R Z7150 u52 52) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3653⟩,⟨⟨(R u7 Z714 7),(R Z5199 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1911,(R Z5698 u100 100),Z1911,Z1911⟩,⟨Z2851,(R Z7520 u52 52),Z2851,Z2851⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4376 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5369 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z6762 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3115 128),(R Z7820 u99 99),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z334,Z4618,Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),Z5508,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2425,(R Z6893 u98 98),Z2425,Z2425⟩,Z3430⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1674 1),(R (R Z5626 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2638 u52 52),(R (R Z7255 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3692⟩,⟨⟨(R u71 Z751 71),(R (R Z5237 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨Z2877,(R (R Z7595 u28 28) u52 52),Z2877,Z2877⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4440 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5388 u90 90),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R Z2210 u44 44),Z6813,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3255⟩,⟨⟨(R u71 Z366 71),Z4683,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z5550,Z1384,Z1384⟩,⟨Z2453,(R Z6976 u85 85),Z2453,Z2453⟩,Z3506⟩,⟨⟨Z625,(R Z5106 u84 84),Z625,Z625⟩,⟨Z1735,(R (R Z5642 u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2714 u84 84),(R Z7359 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3754⟩,⟨⟨(R u1 Z825 1),Z5266,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1997 7),Z5796,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,(R (R Z7668 u85 85) u99 99),Z2923,Z2923⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4173 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5334 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2054,Z5851,Z2054,Z2054⟩,⟨(R u57 Z3021 57),(R Z7740 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z291,(R Z4482 u100 100),Z291,Z291⟩,⟨Z1182,(R Z5410 u90 90),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6847 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z440,Z4969,Z440,Z440⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5598 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7118 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨Z680,(R Z5161 u84 84),Z680,Z680⟩,⟨Z1885,(R Z5672 u100 100),Z1885,Z1885⟩,⟨Z2826,(R Z7453 u98 98),Z2826,Z2826⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5353 u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2095 57),Z6737,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R (R Z7766 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4551,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5439 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2404,(R Z6876 u52 52),Z2404,Z2404⟩,Z3385⟩,⟨⟨Z512,(R Z4998 u100 100),Z512,Z512⟩,⟨Z1594,(R (R Z5614 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7156 u52 52) u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),(R Z5204 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1921,(R Z5704 u100 100),Z1921,Z1921⟩,⟨Z2862,(R Z7530 u28 28),Z2862,Z2862⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5373 u90 90),Z1077,Z1077⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6785 u98 98),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R (R Z7825 u52 52) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1361,(R (R Z5512 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2434,Z6898,Z2434,Z2434⟩,Z3446⟩,⟨⟨(R u76 Z583 76),(R Z5070 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1704 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z7270 u52 52) u98 98),Z2646,Z2646⟩,Z3710⟩,⟨⟨(R Z782 u32 32),(R (R Z5241 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5750,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7610 u52 52) u98 98),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4447 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5392 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2221 108),(R (R Z6821 u85 85) u98 98),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z5563,Z1391,Z1391⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6994 u28 28) u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3521⟩,⟨⟨Z632,(R (R (R Z5117 u32 32) u84 84) u96 96),Z632,Z632⟩,⟨Z1773,(R (R Z5646 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2719,(R Z7378 u99 99),Z2719,Z2719⟩,Z3759⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z5806,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R (R Z7685 u52 52) u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4186 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z5341 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨Z2070,Z6713,Z2070,Z2070⟩,⟨(R u57 Z3031 57),(R (R Z7745 u28 28) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z295,(R Z4494 u100 100),Z295,Z295⟩,⟨(R Z1203 u32 32),(R Z5414 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2321 u61 61),(R Z6857 u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3353⟩,⟨⟨(R Z461 u12 12),(R (R Z4980 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5602 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2535 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5183 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1897,(R Z5680 u100 100),Z1897,Z1897⟩,⟨Z2830,(R (R Z7466 u52 52) u98 98),Z2830,Z2830⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4330,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R Z5358 u90 90) u100 100),Z971,Z971⟩,⟨(R u121 Z2112 121),Z6743,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7777 u99 99),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4579,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),Z5462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2408,Z6885,Z2408,Z2408⟩,Z3412⟩,⟨⟨Z519,Z5028,Z519,Z519⟩,⟨(R Z1602 u96 96),(R (R Z5618 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7200 u52 52),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3671⟩,⟨⟨(R u71 Z736 71),(R Z5210 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨Z2866,(R (R Z7568 u28 28) u85 85),Z2866,Z2866⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4429 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5379 u90 90),Z1082,Z1082⟩,⟨(R u108 Z2166 108),(R Z6791 u52 52),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7840 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5516 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2441,(R Z6922 u28 28),Z2441,Z2441⟩,Z3471⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5080 u84 84) u90 90),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1723,(R (R Z5634 u32 32) u96 96),Z1723,Z1723⟩,⟨(R Z2662 u99 99),(R Z7295 u85 85),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3719⟩,⟨⟨(R u76 Z795 76),(R (R Z5245 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1984 7),Z5775,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2909 128),(R (R Z7633 u28 28) u85 85),(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4453 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5396 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2269 108),(R Z6829 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5585,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2487 108),(R Z7000 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3550⟩,⟨⟨Z646,(R (R (R Z5121 u32 32) u84 84) u96 96),Z646,Z646⟩,⟨Z1791,(R (R Z5650 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2738,(R Z7416 u99 99),Z2738,Z2738⟩,Z3763⟩,⟨⟨Z864,Z5300,Z864,Z864⟩,⟨Z2030,Z5817,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7694 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31708 ok31708)
