import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490121) (lf 96768029491236) (lf 90117)) (node (lf 87045020344130017658339344) (lf 963856087935844376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56629748359235) (lf 16643981424) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616103) (lf 76974940848136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900799099506311300) (lf 3219847) (lf 1044946176573243466) (lf 900799099506311300)) (node (lf 33538124898341) (lf 1035944469373550616) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947084) (lf 7822284278442500816950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906472108) (lf 828747003226963980) (lf 15906472108) (lf 15906472108))) (node (node (lf 11879456909) (lf 12885426183) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 85769423634460) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 116554944118842) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1117028512710705334) (lf 91269397528596) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261021641035644936) (lf 117653516009483) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565935550622) (lf 136351656640566) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810645) (lf 1008918473831350348) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3490133) (lf 104464745218086) (lf 1204359)) (node (lf 1008911880453062800) (lf 819224) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466154191170060422) (lf 94565516656684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 105562176487435) (lf 7674755366246876266558) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 126451354222616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 918834386253217846) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 8560036924712169029644) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 15033524320) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 8265060165114212745244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728659) (lf 136347495825466) (lf 1728659) (lf 1728659)) (node (lf 761917) (lf 8560226080294565445652) (lf 761917) (lf 761917))) (node (node (lf 51129505521685) (lf 954875280517398604) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115288670369) (lf 12885721152) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393488019486) (lf 1008922872280514644) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178785) (lf 936849887898239002) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7453340383171314171946) (lf 2483134469)) (node (lf 1351717) (lf 1035927976698888216) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 918828888695078956) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498697) (lf 8560172030501967134728) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253963) (lf 9328607256) (lf 130855037943876) (lf 253963)) (node (lf 11879702695) (lf 10469900316) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 100062672486454) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 819749699241558060) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 9150593952646429409308) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 96767089967126) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 116557561544788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 13691027532) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401323032608) (lf 1117010363385938006) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375405) (lf 127553684439066) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3457393) (lf 8191291214212866113584) (lf 73735)) (node (lf 1035927981531652230) (lf 918844280247222296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 1116987273641754668) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13355938164705535475786) (lf 7674512144379207122956) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695903) (lf 774704907143184412) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 7379517370382741323804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 1116998268757737530) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 8781650055176219508748) (lf 991351) (lf 991351))) (node (node (lf 84023517546408279848181766) (lf 900819990360948790) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 14966939803) (lf 109958277136456) (lf 14966939803) (lf 14966939803)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 9060614244) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 14362214486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7517061220) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 104464342564896) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 8560145024297365651492) (lf 155659)) (node (lf 106113677910173) (lf 85769020735512) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687948871) (lf 7822239236948668891180) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427854647335) (lf 6272568599774962565128) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1138699) (lf 3441021) (lf 15570763880) (lf 1138699)) (node (lf 33538124849165) (lf 117654455762968) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301387) (lf 8486367065097252634678) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211047) (lf 84671790792716) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940553) (lf 13422878792) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 7822284264148849655836) (lf 12416491669) (lf 12416491669)) (node (lf 5839167571) (lf 1117009263874179130) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 12349243412) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10404098780955983101962) (lf 136348770959418) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581121) (lf 14227767354) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 112157300392012) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7305658335394219212826) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3178845) (lf 108862791794726) (lf 1335435)) (node (lf 3422855203) (lf 16643981336) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453701) (lf 7896071249239915102252) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 855785093397463048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 136348502523915) (lf 122058542137406) (lf 95118293082253)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 954863183272247350) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 7453250294686092181516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9150503880653881835548) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879316) (lf 900825485704495168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941725) (lf 6272586621870053474326) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 112159246549068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194036617376) (lf 136352327729216) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025162911) (lf 116555749556308) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195173) (lf 7674701303260138422298) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 108863060230186) (lf 9463472261)) (node (lf 94569074278532) (lf 112155286781976) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 7896161321232462676012) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642341) (lf 8560181037701221892104) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187979) (lf 117656804573208) (lf 122059079008326) (lf 1187979)) (node (lf 12819226795) (lf 7084324429206577840156) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 1035927977370370102) (lf 14966989007) (lf 14966989007)) (node (lf 13651122103079349665842) (lf 8781505939988143390732) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295474325) (lf 864785690750451723) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 1035913683316555804) (lf 136352328261814) (lf 136352328261814)) (node (lf 122609976631495) (lf 918844282260521032) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 117656804687958) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 136353133035596) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 1117010363386036310) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3391859) (lf 8560289146082511536176) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 109957874253848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 864791188308705334) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 6272568601973985820684) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 85771235967004) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 819740900799725596) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553901350691461298487312) (lf 1008916274136809530) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974951) (lf 5903651739295679725588) (lf 974951) (lf 974951))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 11543642156) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060556288154) (lf 1117002666804592712) (lf 122060556288154) (lf 122060556288154)) (node (lf 3260685) (lf 7674755344256643710998) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 9060614250) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1117019159479058534) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 8781532972581023940640) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 122056797306916) (lf 548899)) (node (lf 123705863938193) (lf 12214255640) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007083520195) (lf 900814488306401324) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643271) (lf 5903651732698609958920) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 3359103) (lf 107764890763326) (lf 614411)) (node (lf 95119232770189) (lf 123152416636952) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 7822320307239519846454) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076833871) (lf 87970325725196) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 13690830859) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 864776897476165660) (lf 11946721428) (lf 11946721428)) (node (lf 14430150867) (lf 123152416636986) (lf 14430150867) (lf 14430150867)) (node (lf 140754200477928) (lf 7453367392674450538516) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 711654513434574986) (lf 1008911876090232843) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187619047604256) (lf 868410) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 1035940071998275660) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 7010528444612839030810) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3408225) (lf 7010555475006696325162) (lf 1597603)) (node (lf 12013838499) (lf 94564711235608) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 864785693569187884) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 999900281473581064) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479093893) (lf 196619) (lf 7674737355146901635140) (lf 112710479093893)) (node (lf 7449485359) (lf 109961632350236) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 9150539923744552026166) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510992464) (lf 7010555458514021908492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 917511) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 954848890426392604) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 8265060184905422045248) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640652382) (lf 7305631311597431685142) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223397525) (lf 112159246647372) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 123158724870216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 116555749605460) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 107762474844186) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 12349472816) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 136347495383064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 9150548925446248644652) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 8560226073697495678984) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695889) (lf 9329000472) (lf 122059750096976) (lf 1695889)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 918839882200645690) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8191246158425383026700) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 963864884028997643) (lf 30238247673875) (lf 30238247673875)) (node (lf 32439015923739) (lf 1116978477548830748) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951430) (lf 954873078876897352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 104463671476246) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 117656804786262) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 1035951066711900256) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 96767761055776) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1071961177267748926) (lf 1122313)) (node (lf 783720904639398026) (lf 954875276826345496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140427) (lf 963870381587251254) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 7453160222693544607756) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 11543863340) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 9150404801462079504412) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 1117002666804314170) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 84672327663636) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870385950048390) (lf 100064618741814) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 109963377180726) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 954875278302806092) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 122055857782806) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 136348770959472) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 868452) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 104465953628222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 8781587015776552484896) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 12349390886) (lf 1204357)) (node (lf 1008894837821505680) (lf 13690830872) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023044291) (lf 1008900880973905964) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 6272631650169745866760) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 3473791) (lf 108864402407486) (lf 1663115)) (node (lf 130304007577765) (lf 7114358808) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 900819988549009462) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 828753600296828940) (lf 16040902830) (lf 16040902830))) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (node (lf 11437260579116744491030) (lf 900805694495195164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761491) (lf 7517012026) (lf 1761491) (lf 1761491)) (node (lf 140754200363192) (lf 108861583835156) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 51129505521691) (lf 105562176880704) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197744825) (lf 112163071557696) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690001951) (lf 963886876006727764) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 7305703371390492999706) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 12349423658) (lf 1409359877)) (node (lf 15235080355) (lf 100059450884120) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 900814490185564204) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 94567328481304) (lf 114362363281476) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 123155772080156) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1008906379203444790) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 909828289194442764) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1008892085149630492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 954868681635692608) (lf 117112082825364) (lf 117112082825364)) (node (lf 17249018081) (lf 8560027923010472411158) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 963886874261880843) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570601027) (lf 13422690376) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348688) (lf 1008923971792142422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 7674755346455666966554) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 8560145030894435418160) (lf 13221666949)) (node (lf 127005875364007) (lf 1035933474257109016) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 9150593961442522431532) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136355080093896) (lf 6272559594774731063308) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 10470088732) (lf 127558247841886) (lf 1302663)) (node (lf 62126769446957) (lf 774704905331245084) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 105559827677242) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 114358605185036) (lf 991349) (lf 991349))) (node (node (lf 47832447000599) (lf 1116987274916986924) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584825526706189451290) (lf 109962706092076) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1108007568553853078) (lf 9150548940839411433544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 123154631311456) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 123159664394326) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564843680) (lf 1117015860944175200) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 12349341728) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 13289062470) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 112157300195352) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 100062672142390) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 6051225687487578062860) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 475143) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 954848888547131420) (lf 1499315) (lf 1499315)) (node (lf 123709085524113) (lf 112157300195386) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 87970862596116) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 105557411708939) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 12214632502) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820701) (lf 963882477154910284) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 6272613645666841002010) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777241) (lf 85765799510040) (lf 53328528777241) (lf 53328528777241)) (node (lf 954873085387358340) (lf 15435956326) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076771388835266596) (lf 13959602256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 7010528450110397169700) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8560081973902582349860) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1008892084880637976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 47834058006599) (lf 819749694074175532) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 8559919828922833928200) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 109960357789828) (lf 3375485) (lf 13960151120) (lf 109960357789828)) (node (lf 24741897609229) (lf 116555346771992) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 7896071254737473241142) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 1116978477548388380) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322158224) (lf 1035944469373550650) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527668744) (lf 7114014731) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565935485086) (lf 12885426234) (lf 105565935485086) (lf 105565935485086)) (node (lf 1810637) (lf 1008918474234003532) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 6493992588950267789338) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3539285) (lf 8560145025396877279270) (lf 1335431)) (node (lf 1335331) (lf 15435874328) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 1116987273641410604) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526567) (lf 91268592222216) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 117656804573195) (lf 111063425695806) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 7517061144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 8486421108292781178934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 828755799320117260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 1106020) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 918820092602056732) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 1711431637323710524) (lf 122055723565076) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477261) (lf 963882476215304203) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197695665) (lf 126456722931776) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321431) (lf 9150593983432754987092) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 12349292570) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 104465013653546) (lf 4630618117)) (node (lf 1315075282931302404) (lf 1116992771199516696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 110514274869385) (lf 918828889097732140) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 8781532959386884407304) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385035) (lf 105562176487448) (lf 111063962566726) (lf 385035)) (node (lf 12819243183) (lf 136349911810076) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 100063075139638) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 819749693805658123) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1035913683048103964) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 105560230625344) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 8560081966206000955414) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 116555749425163) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 126457528238156) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 1035945569153761366) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 8781650062872800903194) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3482023) (lf 122057602613296) (lf 188423)) (node (lf 1400875) (lf 954873077803057176) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 1035922479812231212) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535475754) (lf 81373255860236) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695919) (lf 85765799510027) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 7527091322972686172188) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 918844280247222330) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 5682272796012252938260) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 918834388602028086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 11543543852) (lf 4362575901) (lf 4362575901)) (node (lf 14161633435) (lf 109958679789640) (lf 14161633435) (lf 14161633435)) (node (lf 3178765) (lf 108861718052886) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 7517011979) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115941660810297348) (lf 136353804124246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806339) (lf 136347495776356) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 8560145022098342395936) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 107763145932836) (lf 286731)) (node (lf 123705863954589) (lf 85769423388696) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 8264961094718503436332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 7305586267904576503816) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 106507) (lf 3473789) (lf 15973417070) (lf 106507)) (node (lf 90673421238059478307651596) (lf 1117010363385823256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323595) (lf 864791191529979958) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211023) (lf 6272613637970259607564) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 13422911560) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 7896071240443822080028) (lf 12349489316) (lf 12349489316)) (node (lf 5839151171) (lf 117654858416186) (lf 5839151171) (lf 5839151171)) (node (lf 141303956299961) (lf 1044936278552674324) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87421711769747) (lf 918839882200645643) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 14362001466) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 112157703045196) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 8191102050933888303130) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3277151) (lf 114360350015526) (lf 1597579)) (node (lf 2886000675) (lf 94561892663320) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 8265006130714777223212) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 882806691161735176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 85770966892568) (lf 127556100358206) (lf 112710479126669)) (node (lf 3288719403) (lf 100066027552796) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 8486457137089800208438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 93467883945996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1106026) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8265096193911231774748) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308434414017740820) (lf 900825486107148352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17181802716) (lf 7305604289999667413014) (lf 17181802716) (lf 17181802716))) (node (node (lf 85837127663781805736280076) (lf 112157300195339) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 112163608428616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038159) (lf 1117009263874310228) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 104463939911706) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 111062083518506) (lf 10000343173)) (node (lf 1368103) (lf 6711361560) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 954857686116761644) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454227529) (lf 7674755336560062316552) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187975) (lf 123154362794008) (lf 127556637229126) (lf 1187975)) (node (lf 16040452267) (lf 7379472334386467536924) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 100063075188790) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 107761535320076) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 954857688062918700) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 1035913683719208988) (lf 34638710399019) (lf 34638710399019)) (node (lf 118211661586583) (lf 918844282663174216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 1044936278686892054) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 117654455762955) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 117661971955796) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 123152416669792) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 8191120068630932701216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3473779) (lf 891817192172601406) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 109958276907032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 900819985864540214) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194667) (lf 828744804203675660) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 8486322014807327686684) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901350691461298454544) (lf 109957874253882) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974935) (lf 6125012668180596998164) (lf 974935) (lf 974935))) (node (node (lf 118209782210711) (lf 963870381587218443) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592315) (lf 136350985551916) (lf 4362592315) (lf 4362592315)) (node (lf 120960373571738) (lf 1117002666804641864) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293453) (lf 8560199059796312801302) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 7517061131) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 15033303136) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 136347495825514) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 108862389141536) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 475160) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486189767) (lf 918828887084318764) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643239) (lf 84671522357256) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 3383707) (lf 8560172060188781084734) (lf 1155211)) (node (lf 130303739125925) (lf 123152819290136) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 8265042165009354391606) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 7010501415318493364236) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (node (lf 12349374612) (lf 864776897878818844) (lf 12349374612) (lf 12349374612)) (node (lf 1745107) (lf 123152819290170) (lf 1745107) (lf 1745107)) (node (lf 1153058410315186360) (lf 7674728321559367811092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 105559827677195) (lf 1286173) (lf 1286173)) (node (lf 1441187618913386528) (lf 917562) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 112157703094348) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7674611231267590848538) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 96768432144426) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 94565113888792) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 864785693971841068) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 1044936277747367944) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552835717) (lf 1138712) (lf 108864805060676) (lf 112711552835717)) (node (lf 3154468903) (lf 112160655638556) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 8265105215404137693238) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992432) (lf 7674638245168773726220) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46730922074131) (lf 1106032) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802102669463) (lf 9150539909450900865052) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 918839884616663104) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652350) (lf 87970996813846) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223397517) (lf 112157702848523) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 13422592072) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 1117009263874359380) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260711) (lf 7453376403172240179226) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 7231979457584931782704) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 900825483422728216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747652) (lf 1008900881242652716) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 122054918258696) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 9060614168) (lf 127557308317776) (lf 1302667)) (node (lf 8781505959783715651750) (lf 774704904525938716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 954868679756480570) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 1008900880973791243) (lf 47830433718291) (lf 47830433718291)) (node (lf 11584834534455804051498) (lf 100067101294636) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 999917328870719638) (lf 954873079279550536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 8560145016600784257046) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 117655261069323) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 14227947604) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714698912) (lf 1035951067114553440) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522871) (lf 8560081971703559094304) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 936856486981271620) (lf 40133852209157)) (node (lf 95669055742090) (lf 1008918473160097816) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921869) (lf 1008906378532044854) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 7674521151578461880332) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 864776894657544220) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 954875276826345530) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 6272613642368306118676) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386419851398) (lf 100063074762763) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576148511) (lf 112162400469046) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 954875278705459276) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749209) (lf 10469212184) (lf 35736342749209) (lf 35736342749209)) (node (lf 954875284611965122) (lf 917604) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 107598678076773038304280644) (lf 122058139672670) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 122056528871456) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1071957877524906022) (lf 1335429)) (node (lf 1008911880453079196) (lf 14227767320) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023109831) (lf 94564711350316) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 90169080578056) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 3506559) (lf 8191246185913173721150) (lf 1155085)) (node (lf 130304007577741) (lf 7517011992) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 7010510422517748121612) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 14362435670) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 900805694897848348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 136347495727162) (lf 14430134467) (lf 14430134467)) (node (lf 958557) (lf 8560181044298291658772) (lf 958557) (lf 958557))) (node (node (lf 15944730714125) (lf 105560632983563) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338127) (lf 9150548947436481200212) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 7674638252865355120666) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 1044936280029069354) (lf 2483101701)) (node (lf 12013887651) (lf 864791188308672536) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 900814490588217388) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7453367386077380771848) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 100064618266648) (lf 8560226106682844512324) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 10469802012) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1008906379606097974) (lf 6375989323) (lf 6375989323)) (node (lf 958515) (lf 12349177868) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 16644104312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 8486511165991677591580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 1008911876358930496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018049) (lf 828753600967917590) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682637) (lf 1008922874092453972) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 136352864600136) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348640) (lf 9150593984532266614870) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244331) (lf 111061009776666) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 107763951239216) (lf 13221798021)) (node (lf 819750800901554310) (lf 105560230330392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747592) (lf 1035922479141126188) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093896) (lf 7010429357724455305228) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 10469212171) (lf 130857453863016) (lf 1433735)) (node (lf 62126769446929) (lf 9150359765465805717532) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 1035933474257109050) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 8560226075896518934540) (lf 958565) (lf 958565))) (node (node (lf 47832447049751) (lf 100059450884107) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575931) (lf 112161729380396) (lf 4362575931) (lf 4362575931)) (node (lf 9076798001593970114710) (lf 1008916274808094792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 107762206408726) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 123152819290123) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 14362116182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430625952) (lf 126450951569508) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3473723) (lf 999900283084193824) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 1044943977549987910) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 112157702848536) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1116992771199549494) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 1105978) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 85768618328092) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 112157702848570) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 8560009907512451268628) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 112155286781959) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372703) (lf 126456051843126) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241755165) (lf 963882477960216652) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 864776894657298456) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 136354877866086) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076773038304034852) (lf 7231754255613330292744) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 93469494558756) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7231979450987862016036) (lf 286725)) (node (lf 87046201075363972919820304) (lf 85768618082328) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 7084369473998944649260) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 81372987424776) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 109960827576454) (lf 3391869) (lf 1044949475108126800) (lf 109960827576454)) (node (lf 33538393350181) (lf 116555749425176) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 8265006136212335362102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929895) (lf 7305604284502109274124) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 12885426187) (lf 10805715081) (lf 10805715081)) (node (lf 12416606357) (lf 7379562406379015110684) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229187940496) (lf 116555346772026) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 96766955749396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 9329000506) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 13422362682) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810589) (lf 9150593979034708475980) (lf 1810589) (lf 1810589)) (node (lf 3227927) (lf 6272640667264605274138) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3359063) (lf 8781505954281794551846) (lf 1597575)) (node (lf 2617548835) (lf 868376) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 7527136367765052981292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 93467615510536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 123154362793995) (lf 114361960628286) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 136347495776280) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 918834387058524214) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 7010528436916257636364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 1138788) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 918820093004709916) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 7896107289032050409536) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 127553281785876) (lf 2105581) (lf 2105581))) (node (node (lf 51129505521677) (lf 1008918473160097803) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 12885770304) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 1035944469373681748) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 7305766421785276301338) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 8191210146121038413866) (lf 4630683653)) (node (lf 11611185315) (lf 105557411708952) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035271) (lf 918828889500385324) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454243913) (lf 7674737322161552801800) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385055) (lf 112159246352408) (lf 114362497499206) (lf 385055)) (node (lf 16040468655) (lf 6715389547731715719196) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 1116992771199893558) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 104463000387596) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 94561892663303) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 85769021325340) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248672278) (lf 105560633278528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 855785094336987158) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 1117009264881107028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 13691076684) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 117655261233238) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 90170691190816) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3539313) (lf 127555160834096) (lf 319495)) (node (lf 58827831877675) (lf 963880277192015896) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 94565517049900) (lf 13893214411) (lf 13893214411)) (node (lf 13355938164705535279146) (lf 5682272791614206427148) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7600842271574581133446) (lf 864776894657298443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 7822239228152575868956) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 954873077803057210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 82473304375316) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 918834388870463542) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 126455380754476) (lf 4094009373) (lf 4094009373)) (node (lf 122060556353738) (lf 1117002666804543560) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195149) (lf 8191246163922941165590) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 9329049700) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 15033204832) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 136347495825508) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 107762877497376) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 108862657576996) (lf 548875)) (node (lf 123708011454623) (lf 1116978477548142616) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 9150404810258172526636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 82472499068936) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 221195) (lf 3506557) (lf 1071984267011932264) (lf 221195)) (node (lf 97318390292645) (lf 123152013983768) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 9150449851752004452406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 7010483400919983849484) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 13690830855) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 864776897073512476) (lf 12349489300) (lf 12349489300)) (node (lf 5839151123) (lf 1117010363385823290) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456441) (lf 7453340371076686266388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671595675) (lf 963875882433953856) (lf 10671595675) (lf 10671595675)) (node (lf 1441187619047702576) (lf 15033172026) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 1117004865827799116) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 6494019610548032061466) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3318163) (lf 122056931524646) (lf 1335443)) (node (lf 11208532131) (lf 900814488306286616) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 864785693166534700) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 85771235328024) (lf 130854635290686) (lf 112711552868493)) (node (lf 3288719399) (lf 10469457948) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 954863183674900534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722695729) (lf 8191120057635816423436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161240211) (lf 868363) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 954848889621086236) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 9150485886046581620800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986864191) (lf 84672461881366) (lf 7986864191) (lf 7986864191))) (node (node (lf 85837127663780156267462668) (lf 112159515033676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 116561655005256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14967038111) (lf 1035944469642133588) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8781505947684724785178) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 127554758180906) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 7114014744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 954857686519414828) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 111059801817096) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 9060515864) (lf 8781695123058330501190) (lf 1302673)) (node (lf 12819226791) (lf 7822194192156302082076) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1116992771199991862) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7453376395475658784780) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 954857684640038923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115755) (lf 85769424027676) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068487) (lf 9150503904843137646664) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 1071957876451164182) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 117654858416139) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 123159530176596) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 123152819322976) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 7010555469509138186272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3506547) (lf 12752191550) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 109958679560216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 7231799293808627335180) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 819740901202378780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461164236816) (lf 109958276907066) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974903) (lf 6272586620770541846548) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 1008906378532012043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 12214288438) (lf 35738356211743) (lf 35738356211743)) (node (lf 122059885199514) (lf 7896161338824648720460) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326221) (lf 114359276273686) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 9329049706) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 136354475212896) (lf 112713432342661) (lf 112713432342661)) (node (lf 126459072495778) (lf 10738376736) (lf 126459072495778) (lf 126459072495778)) (node (lf 3522881) (lf 114359947362336) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 96768163708966) (lf 1106053)) (node (lf 123708011454609) (lf 12885426200) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 954857684640153644) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726957799) (lf 87970057289736) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 3408255) (lf 8781532989073698357310) (lf 1269899)) (node (lf 130303739125901) (lf 1117015860944044056) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 900819987743703094) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 90169349013516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 14227767307) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 9150449837458353291292) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1117015860944044090) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477880) (lf 107762072190996) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143888236565) (lf 105560230330379) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 16643981370) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001999) (lf 1117004865827897420) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 93468823470106) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3490145) (lf 8560081977201117233194) (lf 1089541)) (node (lf 11476983971) (lf 94565516541976) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 9150449846254446313516) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 7231979435594699227144) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552966797) (lf 94567060045848) (lf 8560181070686570725444) (lf 112711552966797)) (node (lf 4228243499) (lf 116558702215196) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 9150548930943806783542) (lf 6376005711) (lf 6376005711)) (node (lf 13577312604388730732592) (lf 96766418878476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 917515) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8486466129995403804700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963908) (lf 8265096213702441074752) (lf 120960574963908) (lf 120960574963908)) (node (lf 210014640521278) (lf 8560009908611962896406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86322065875085) (lf 1117004867103031372) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 126457259802696) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 1117009263874408532) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 7674737332057157451802) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 7453340386469849055280) (lf 13221601413)) (node (lf 100617059360931) (lf 963875879145439256) (lf 100617059360931) (lf 100617059360931)) (node (lf 936859236700815496) (lf 1008900881645305900) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16644907238) (lf 127552476479496) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433739) (lf 7516389387) (lf 130855843250256) (lf 1433739)) (node (lf 1450033) (lf 8486276978811053899804) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 963875879145439290) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 111060070252556) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 94567060504620) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051482) (lf 11543199788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108007568553951382) (lf 954873079682203720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 14227996756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 123152819372128) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 8781442900588476366880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 13154844740) (lf 40133852274697)) (node (lf 94569476931722) (lf 112156897542168) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132458688581) (lf 100062269489206) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 82472767504396) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957257) (lf 12214255627) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 900805692213379100) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 1008918473160097850) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341815) (lf 116560447045686) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 9150539935839179931724) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 130851950936086) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793625) (lf 774704900767711256) (lf 53328528793625) (lf 53328528793625)) (node (lf 7822338331541218279556) (lf 16643981412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 909831586185822270) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 127554087092256) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7231979452087373643814) (lf 1597573)) (node (lf 8265006124671624773776) (lf 14362001432) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7896134315035445444742) (lf 1035922479140782124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288167) (lf 8560027915313891016712) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 3539327) (lf 8560181067388035842110) (lf 42334217805837)) (node (lf 130303739076749) (lf 136347495727128) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 7822338321638029361206) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 7453232280287582666764) (lf 16040706222) (lf 16040706222))) (node (node (lf 10134659219) (lf 15033171975) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 9150485866255372320796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 126450951569466) (lf 14430134419) (lf 14430134419)) (node (lf 893021) (lf 7674755343157132083220) (lf 893021) (lf 893021))) (node (node (lf 18143888187405) (lf 1116998269764829248) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 117660629778496) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338079) (lf 1008922871475208276) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 891813891624452122) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 1071957877793341482) (lf 4630585349)) (node (lf 15235113123) (lf 900819985864507416) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 900814490990870572) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243941) (lf 7674728314962298044424) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980775231620) (lf 100064886702104) (lf 122058944790596) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 126454307012636) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7231979437793722482700) (lf 974947) (lf 974947))) (node (node (lf 10182981046451145187332) (lf 16643981323) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651826838) (lf 1008892085552283676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960574849172) (lf 8486511185782886891584) (lf 120960574849172) (lf 120960574849172)) (node (lf 17248821441) (lf 91269531746326) (lf 17248821441) (lf 17248821441))) (node (node (lf 720662262378037388) (lf 116557293060180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 116561923440716) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600452128) (lf 117654858530902) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260715) (lf 8560226083593100328986) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 108863462883376) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 105560632983576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 94565114347564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16644907208) (lf 7231790286609372577804) (lf 16644907208) (lf 16644907208))) (node (node (lf 1695879) (lf 10470121500) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 819740897981153308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 105560230330426) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 122055186694156) (lf 958549) (lf 958549))) (node (node (lf 84022336846697872777953286) (lf 864791188308672523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 116559775957036) (lf 4094124077) (lf 4094124077)) (node (lf 14967005387) (lf 1008916275210747976) (lf 14967005387) (lf 14967005387)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 9329000548) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 126458199326806) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 126451354222692) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 1044936279357980704) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 1071965575314260038) (lf 79174032212100)) (node (lf 33538393350187) (lf 1117004865827602456) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132727140365) (lf 7379562420672666271798) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 475147) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 1035913683047759900) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 1117004865827602490) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 112155286781963) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 12214681654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12839366271999003951132) (lf 9150548943038434689100) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3227925) (lf 7305631313796454940698) (lf 3227925) (lf 3227925))) (node (node (lf 35736342700049) (lf 900805692213133336) (lf 35736342700049) (lf 35736342700049)) (node (lf 954875284611965060) (lf 917610) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8560054952304818077732) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 104464611000356) (lf 548869)) (node (lf 87046201075363972919787536) (lf 1035913683047514136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687899719) (lf 7379517379178834346028) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 8559955857719852957704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960827576452) (lf 3416479) (lf 14899675230) (lf 109960827576452)) (node (lf 26941055082509) (lf 1117009263874179096) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 864791190724673590) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211051) (lf 7453178237092054122508) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456905) (lf 12886040640) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 7527136358968959959068) (lf 12013838485) (lf 12013838485)) (node (lf 1728595) (lf 116555749425210) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 855785094202769428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 7516667915) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 13690830906) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 1035940071327170636) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7010510430214329516058) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3490135) (lf 107763280150566) (lf 1204363)) (node (lf 2885984291) (lf 917528) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 96766150443016) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95117487743109) (lf 9060614155) (lf 8560226103384309628990) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 136347495825432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 9150503894947532996662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 7305676342096147333132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 918820093407363100) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879364) (lf 900825485301841984) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105565) (lf 5903651740395191353366) (lf 2105565) (lf 2105565))) (node (node (lf 85835946946058649289785356) (lf 1008918476045942860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197630113) (lf 12885819456) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162959) (lf 116555346903124) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 7453340374375221149722) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 107763548586026) (lf 4630814725)) (node (lf 11611185285) (lf 109955995090968) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 9150503889449974857772) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755017) (lf 108860778528776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 116557292929048) (lf 8560226107782356140102) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 774704901707366428) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1035927976967716918) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 8560145011103226118156) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 94561892663307) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 85769423978524) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 105560633327680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 12349259798) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1008923973335646294) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 13691125836) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 1117010363385987158) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 8560027928508030550048) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3359091) (lf 130853695766576) (lf 581639)) (node (lf 58827831861283) (lf 1008916274136809496) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980291) (lf 1116987273641852972) (lf 13758980291) (lf 13758980291)) (node (lf 13355929156955920744490) (lf 6124994649384040972300) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 85769020735499) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 8264961085922410414108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901283135817486237712) (lf 963880277192015930) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 954863185621057590) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 11543593004) (lf 1564735) (lf 1564735)) (node (lf 122060556353690) (lf 109958679838792) (lf 122060556353690) (lf 122060556353690)) (node (lf 3244301) (lf 8560181045397803286550) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1117019160485757030) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 126458870415456) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181459523) (lf 1117019159479009382) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 8560172043696106668064) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 114360215797796) (lf 286739)) (node (lf 106113677893777) (lf 11543085080) (lf 106113677893777) (lf 106113677893777)) (node (lf 118210990497987) (lf 864785690750566444) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777123) (lf 8559964864919107715080) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 352267) (lf 3539325) (lf 7674728344649111994430) (lf 352267)) (node (lf 97318390292621) (lf 1035951066443415576) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 7527172402059630149686) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960551) (lf 7305631306099873546252) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 13691314252) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 8486367050803601473564) (lf 101167016476820) (lf 101167016476820)) (node (lf 12470386349580669698066) (lf 123152013983802) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 141303956185273) (lf 104463537258516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 963875879145439243) (lf 10537361555) (lf 10537361555)) (node (lf 1441187619047702560) (lf 819258) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832803997) (lf 1035940071595622476) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3375457) (lf 127554489745446) (lf 1597587)) (node (lf 11476967587) (lf 954857684640038936) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 8486367059599694495788) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 12349145096) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293049477) (lf 1105944) (lf 8781695118660283990078) (lf 95118293049477)) (node (lf 4228259887) (lf 105563585773596) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 954863184077553718) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 8560054939110678544396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1138794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 954848890023739420) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 7822338327135587500096) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7449862207) (lf 828750302432985110) (lf 7449862207) (lf 7449862207))) (node (node (lf 85837127663781805736230924) (lf 112157702848519) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231053472) (lf 117661166649416) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1008928926440472734) (lf 1035944470044786772) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211559) (lf 7305793443383040573466) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 855785096081817648) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 7516667928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 9150539918246993887276) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 114358336749576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 126452897726488) (lf 127556905664586) (lf 1433745)) (node (lf 16040452263) (lf 7895981168451274506268) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 900825483422728250) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 108861046964236) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 963864887317676076) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1116978477548781596) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 7896161336625625464904) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 7674701301061115166742) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 117657073172566) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 14227898452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 1117015860944076896) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 7674638256163890004000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1044939579503476798) (lf 1630343)) (node (lf 96218878664867) (lf 1117002666804314136) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921925) (lf 954863182198292534) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 7305586270103599759372) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 11543085067) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 819740901605031964) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 109958679560250) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 100064887128118) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 8265096220299510841420) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 8560226081394077073430) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 136348502524016) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 15435874404) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264549) (lf 855780694075883568) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 855785095410728998) (lf 1138821)) (node (lf 864779649745649808) (lf 13422362648) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486173379) (lf 963864884029112364) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 8560009900915381501960) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 3441023) (lf 7674737351848366751806) (lf 1400971)) (node (lf 97318390243469) (lf 126450683117592) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 900819988146356278) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902862) (lf 8560027917512914272268) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422740499) (lf 14228217940) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 900805694092541980) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 7114358842) (lf 14295916691) (lf 14295916691)) (node (lf 136905708339384) (lf 7674737328758622568468) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143888236557) (lf 105562445267008) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 109964048269376) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338135) (lf 963886875201421396) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 828759098794573850) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3514795) (lf 891813892698193962) (lf 872488965)) (node (lf 12013854883) (lf 1116987273641295896) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 7822320301741961707564) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 104462731952136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 94560952975371) (lf 111063828348996) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1008906378800791606) (lf 7449747535) (lf 7449747535)) (node (lf 974965) (lf 8560081960708442816524) (lf 974965) (lf 974965))) (node (node (lf 10182728842672787832836) (lf 1138800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960574963860) (lf 954868681233039424) (lf 120960574963860) (lf 120960574963860)) (node (lf 210014103650366) (lf 90170020102166) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521223348365) (lf 963886877550231636) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 13422641224) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1008923970986836054) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8191246166121964421146) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 104465416306736) (lf 11074183301)) (node (lf 127005875298467) (lf 105559827677208) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560226109437932765320) (lf 1008900882047959084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249672) (lf 130851011411976) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695883) (lf 136348502523928) (lf 8560289163674697580624) (lf 1695883)) (node (lf 62126769446959) (lf 774704904928591900) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 1008911876090232890) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 8781559983183671934988) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47830836387863) (lf 94565516541959) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455803985946) (lf 105564659515436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1108003719927611542) (lf 9150539933640156676168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 7453367393773962166294) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 123152416636939) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 136353669906516) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005126304) (lf 1117015860944126048) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391803) (lf 855785095008075808) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 1044942878038360132) (lf 9739988966106397196292)) (node (lf 95668988559498) (lf 1035940071326973976) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 1035927976698921014) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 8781325796003048243212) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 12214951990) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 918820090991296540) (lf 3959840787) (lf 3959840787)) (node (lf 114912724066449) (lf 1035940071326974010) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130775) (lf 7305631310497920057364) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 1116992772475125814) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309023) (lf 123157516910646) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 8265105227498765598796) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732825) (lf 819740897712504856) (lf 35736342732825) (lf 35736342732825)) (node (lf 918844288368394372) (lf 15435907174) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 13288513606) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 8781695102167609573408) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 7305766428382346068006) (lf 1138823)) (node (lf 1008911880453079184) (lf 15033171992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 94565114003500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 6272640657369000624136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 9059893259) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 126450951569432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 8191102043237306908684) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 15033491552) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 7822338307344378200092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 7517061178) (lf 1728707) (lf 1728707)) (node (lf 892989) (lf 114359142055956) (lf 892989) (lf 892989))) (node (node (lf 33537319477269) (lf 109958276907019) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197744801) (lf 123158187999296) (lf 141300197744801) (lf 141300197744801)) (node (lf 6376054863) (lf 1008922871877861460) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 909828290133966874) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7231979454286396899370) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 100062269456408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 9150485875051465343020) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 107761266884616) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139275) (lf 3892510731) (lf 127556503011396) (lf 139275)) (node (lf 11879702699) (lf 10469851164) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1035927976699265078) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7305766414088694906892) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 16644137080) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1008892085954936860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1008911876761583680) (lf 1761367) (lf 1761367)) (node (lf 141303889002688) (lf 7010555464011580047382) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 990879889489084564) (lf 1035944471588290644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 117655261184086) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 8781587012478017601562) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3441009) (lf 114361021104176) (lf 1105927)) (node (lf 1035927981061849222) (lf 1116998268757737496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 94565517000748) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 774704906874748956) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 7084369465202851627036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 105560632983610) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 864791193341919286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124061) (lf 117659287601196) (lf 4094124061) (lf 4094124061)) (node (lf 14967005339) (lf 9150593976835685220424) (lf 14967005339) (lf 14967005339)) (node (lf 3260681) (lf 8781532967083465801750) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 7517011975) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 14362165334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1117019159478976612) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453340377673756033056) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 13557497930) (lf 900799099506311300)) (node (lf 26941055131661) (lf 116554944118808) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 6493947545257412608012) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 1138746) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 85769020981276) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1008922871206674490) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577650871) (lf 6493992585651732906004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261025489527685140) (lf 117656804573242) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105565935550638) (lf 12214730806) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843421) (lf 1008918473428697164) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 87971265249306) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293657) (lf 954848888546885656) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 16643981418) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 7674476113383164837896) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7010555471708161441828) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25e23c2c7850f21471e00980c7238e1d0a921c11d06191efe41687bea397025c8e5428d845e0a32920c0e30a051fce43787f2a47f04748dc47ff8fc21ffa91ec2c50d391d363a680c68ee31dc4063477b80720184078819500f21dec09b521d812e487291dd221072548e608082e6851b025c1468274a46f47ec100523586520eba8e9c22d23a548ce03080e9013e01e4918c75d0ecd09a61a78268a43301b490c522f85860e0a916c08f04d148ae0f3833ea32b1b648ca522986b60dac1c65227857e09da912c8950faf221c3eb47bd90ae1ef2911c069009643ca909c0692425205608582ee8edb20543f0876c8ed71efc416876aa3db024c080829723d9488643a87e68e831d0440a521f84820c4290ec235058e09da90dc2c104b51c1e383872310e6221c44251db819a03648ed47538ea6208290cc2c12349141628285baa32b1b8438347d5a4121f54449919490eb21dc43a47778eee031a90bc1310619485641388371135206e443881aa427041c8ed521184260eba907c6eb0b2e1cd2906c1e7070d482e31f9100a4130bd41ba8354a35b03fc8d6520784920c42902c4cb0d391dee3bd88810eb501f6026807ca407135c34e5201899603928ffc2d10d3901f6034807d01a21a728dcc06b03d646e28fec26b018e471c3dc47b190de1ec28fdc7a50ebb21bc3ae47c580ca1f128fcc0fd00f947de0bd8200a3eb224c3ea51f381c20e1a3e2c03900ed1d96440876485bf1f1416f51f191221cd2882c6d9232222463919105112147be876883aa37f1b248df883aa3db014c05b51e5811e019411591e504d647ae3d791e991021ee23d6c21307611d8e03291e48e9b1dbc43f87628e931ffc3a0c0c70e9a1de2003c7ad0f6a1d043a487590ffa001a3b9c773018d001e003807a8ff721bc3fd51e78f6a20b43fe51e58456093a8f1c07700060572170c2e1018d478604f91df85ba1d948eec8810f8d476e025807ca3b344fc06347cb8f96031a3c2c86f0f09475e3438a26a27f1e1443787728f971dd489f815c85c31ddc17087490f95001e003840ca35b024c0db91ac8e8b018c3a251d580c600ec078817b00ee46be06391af0eb1474e166806d0652096a8e8c8570f25470e8e187aca39f21fc3d6478f91021e3a8e6c2a3054e025c16491cb845e09da3fbc87f0fed4726063878f238f22043b847a18f42080a3a2c115018e1dc43a2878f03111ece08e816c8f0f1e1c42b87b2a38b057403b87818f02470e43f87588f471e8c8e0c8810ef546fe4498866a36b025c8da51bd8e921ed28ddc887109946e6195816ca36f1ed406387490eed46d61648272a36708ac12651b185ba1f1606387c5235f21fc3b751ad80a202da8d5c0cd2353033c1c351a780da0b348d2c22d04b5020e0348082a34701b4166822d04b9218644c86b30ea31d4443051a18dc21ccc877870480ff013c03f50f3820a01f21c0c6e121e50dfe1c080df06fd467e0708382a33b0fac3e9c58d0a691d563aa87d2a33708dc11c86d6a2cb16448b251998ca21c423a9c75310f5465e2ba81f90b7546563f1838ea32702ac256475790e21d5c44891918dc21cd28b6d16d0fa945d617c830c8b7b1c8c2de91751109463e37c83430e29463637c873b068a1c528c5c8350ea61fac1c75189846200ca8c3c7e30eae22448c15185845e014c124517d8a2245f28c1c6ed0e694606288917f8b1e45f60a48536a2f70e3c18e91798fc61f3644987cca2ef206c8bac88710611c2636c8708a2e7160c395517182b20c7240ec87710391e2e3a9878aa2df015c124516d912621c23a7c74f0fa20c728b5c819104b224c41251698dae459e016802f0bd9459610780ab0381458e37981590a89458616d81fd0725457e1638270a2bb1ce4388515b8e621ac4448889310b545662dc850590ea21dc41944fb89f6034428251578dda0dbc18d51558dba14242935153803200bc1fa51519d960a1c82d514f859209c28a6c069020e01f28a5c6110dad4526727842f1c8d451e39c8718a28b0b7c3d6887f0f89450e06880e104314506037841f0df6107289fc8570f0d44f620f913b8c22186c36b513981ae037401951378ce644d636d85fb22671c8c41f8877111108c611882330dad154e37d855300de133420f513180de133420e512f80de1c4437a86f7084944b62c484a8a2571b2c3688554a2531cec38c51278dea1c5a892c105224701a403e5121823a0532110c5890959086e11080cd0435447e33f872aa23b172488dc4c90a05446617780df0439445e08583a105dd4456162869e8ab315643668552a227173c2e6872aa223171c2e1872a8b8b078c10b82190e7a1714395510f8aaa154c37d910d898e01bc21f83bd083d113603484c7088e107a03fc0690212113403f510b8e460e3444288870fc9442633f91078b221caa882c8931105440e1658272a2031b6438385f521ff21cc41ec887107943f633f90fb8b121caa87cc6d5028a0c3287bc4f309f2039287ac6d90dc218d431c863b0d0643ce38390f18e6643be43890ed91262242875c6d90dca1c22874c6d10d9a18d431782cf04b5439e36c8b138dce1c22580cb1306b60d8c5804b1396260d7c66f50e58a2a145c01950e38cee0b6435a50e185ea0da41ad8352887b137421e50df8cea15cc23f47058db21c1286ec4df09c6361221ec4070879) (ReplayFast.packedGroup 6 0x92417d830ca62303bc021847b01454c3e0c8812d0ac94c360ef839b043d4c2e0f0821ea61307bc2d74627807601ea310c6210c4e1b5a983c5ed0dad4c1604981c2a6070f241e386d6a603444c10d52ff85860e5497852fda3aa0fd297dc3a70e554be6263841ea5ef144429a52ab85364aaa97ac3a30e55470e8e1824ca5e70be418552f1821e0bba977c4d308494bb6220841ea5d7040417752e9806e01da973c5c9043d4b960f6816ca5c7037c10b52e1821613fa96fc58d0e554b7616182eea5b70b0c0f79274a5b30534090830aa5af14448ce440b876a102a96ac11d02e94b4e8ea83f8a5a300dc0cb9236a59f093c008840ca577135c95d52cda3f6080a965c4d30839479e14191e6a593163429b52c78212448a88cd1190ecd4b16263841c911303fc44452c3819e03341c1429d853a1caa960d1f510d54afe01883f6a57b08c41245145855a18043539145049d1e863b787a0a4b31dbc92c52bb85a21a7a95cc3bd08494ade2a58876a56b0e241c252b389aa4ac61de841ea55f0ed420652ad898e1092955c49d01754aa63f68722a54f177c88052a583c2085a951c67310154a861688382a53f20442725293a26617e2948c1c9032a00e491b525d877a0fda927c103093602ea919c3bd07f1479e0208227013e1dac13551e58e4647863f6838ea3ab0f0c1e086d6a34b014c14e84a1017544f61688384a2331eac12150df8096448a136c19b04d9224e44188350b71223e156888d81da010414388809117043427e433d867a05ba3ddc7bb0f6246ca444c503252613fa443c051036e4a4219ec6ff066d09b6089826c866b0cd4367833c910b479c206474583aa1d12440c08b23c11d36045874c90ff0194927487780de44f23a4c4b90e91001e033800690df072c8ea45538aa61552136c2b504d909a604782688ef7044c3bd486d811648ca431c10b223105760e5815c90b3072c8d2485781164972428c2b323c901ee030807a80ef018403b407980c201e22fbc6db0bed17e636d85f8830f02340c3424d80ca0932051c08b0145029604580a484d7023c1354189811a0622206c0670819027e045809e8817019c205425180ca0942129c06504a5093e032824e82c7018c0b1415f80c6057a0b0c06302c1118604884608143022c050484789c2437a295c6dd0a5514be36e852e8a5b1b7429645298dba14a2293c6dd0a4d17ee36d85fa8be71b6c2f945f58db617d241fc877108d1f4643b87d0906f21dc41f480b910e21b2401c88710151e6644387988e8f21bc3a347ab90de1eaa3bec86f0ef91dbe43f876e8fdf21fc40147ed8fde1fb23efc7ef0fbd1e7e3f7879e906b20dc41a4827906e209a410c8371041203e41b880e900320dc400479d906e1e72425c86310a121264318848901b218c406484190c621023a5c8930e952116449884a8fc3224c422450f8fc2143a416c82d10b120ae42b882a8f4f215c3d3474391021d0a3d4c8810f511c8e447872291072234391486d910a1c8a435c8830e45219e44587229053222439146c990da1b2240bc86b0d911d2e43386c88afb20a42be450f902e143a009c74b00251d1e3a380128e871d0c009523781e2018491b529d80c20724079817d0072065491b51b380ca46ca90dc06d24354a6e37a9198a5331bdc38a515f812e457a8a7c097229d4476086911c817b024c05e40bb812602ea12dc06d04b511ae04c846a84bf01b412f425d80da0972130c06d04c109de04b827684e3025c1384273812e09ca13ac09704e9107e037841e82db01ac0b6417380d605ca0bac06b02e9021603480848173024c05c40b7812602da0b8c06b02e105be035816e810301a40404191812a0642210c06f0841108e0378422883b01bc20e5227812e489a898c3c5226108063d28200a46f48dc03b529783be1ece03587b2a52b126c27f47c390c61f0a3e2c0f30f894a4e24e9112a52303fc04980b9016e08649458216a1f71cf487d528f80d6077c0b6528d8cfe0a828eec6f70e2109b604781d3069e09b40c347b9a3ba1ee2879c06b03be43ca945c73d21f94a26067869e8f2719fc251442580de1092136c79304d94a1e2d787bd8a3215aa3c9c7bd0f254a1608684fe900f1f84403478d90fe1e32941c08b01da0a1c020809e82bb04440bb815ca50300bc1fd527f812a07a493a527d8a6e0fea93dc22d0491440e20a85568eeb025c88146a185961a82063c775018d47e6024806923f149e60269124a4ef01348a65275821e49ce26480e48e9b1d34051527195ba0dbc57950f382da00648794087809e021a3bfc8570efd498e2689262a4df2d5c1b58b54a4b71fdc3ac474980c202443a4925a90cb21943f787ed072546ce15991b2a4db025c15f80e4a27f031c89f815ea4d72fe43478bfca4d32fdc3438bf8a4cf034407182ea909b21344439265912a1cc2931c2cf0d39498618b8760a4bf0344177525d806e028a92dc4b100c20eec218840ca4b3204427352578e9a027a92ac4d10d39494e165869c8ef31de40635251819a037c175476f8ede031a927d1b7049d21a644388690d9149361b58b6ca4970dbc63851c580c24712924c0e101be1a728f1c75d0f91471601d8076a34b05ec07882ad0ec11ed606f80d923491d860308761105a1ed4126800f000a47123b0c0610ec21e248f15247819a037c177524586ea)) (q (ReplayFast.packedGroup 6 0x3bba1a8c3510e4e0d1c49f892101aa034c4748b12922f4ce441448e981a603242bf821886a30d1c49f8351124223a404c809511ba23dc45993170ad615a4a19891b0a0e164c8b589169c230a0c13d8eb091d3034c064821886a350741a3893f12423964474835111ba269c4d0d4331f050d46132834f06a226824e7c0d701a6026404a94210b5e15a24d0c8d112de50847468159139d23a60648017012a3bb413289a11cfe39e4184912311a223a44ec81f91e4e3ba40bc8e109ddb035413c80c90126025c04a8e7d1e523bb47c0828705d63e32776c097012a3de418489a71dda05dc4564e7f81260254141827b1cfd3a4e749827f1ffd3a2e2f085f49cb31cf413c80d501a603241758b13870e0eba4d3c0972852269c0cb819b1de5269ea148093012e39640ca8e8a934309e4a0d49218126025449089658b16084c0e0492181aa0d7406b80d3003e024c04a89a112ca16448b281c3074a04c40a4872b0cd2245c4908571134d26861ae86d90cfa26844ddc82910ea4d624d3c6d9110620a441093549343024c04a856f0aee15cc0e18149137525961ae86d9012602544b289a7162621d4a1a88290ade15c40e18149134150d633889aca867026404a8581286545c63799170a2d715e43798159026a15148b585289f07009c00b814c9cf3024c04b80951cf23e0413f8f82a867144c2b54ee38126025c04a829f054a0e8473dc7290381399673d83171dc63c9c0ce8e64a8631f447bbc14f06393bae30786d69cf7024c04a8f771dd6067473d542f90ce1d4435843598ce209941ac8663285b212c3ed542b90ce21042f954298126025c04a8e7d1ef2067477654259096198aa11c2a3281b035406482eea69f4d3c3314f7b863a508c3824ef591221cca4f6c35d28192796324893693bb2774339866d13d927764ee866b13c93bbe04980951cb7396c7774e8d8dce509272dce5b1dea066c746474f8e9e225a777ceef1ef5509e14c82eaa84b0c7438494238eaa21f2a10c099012a1ef281cc097012a3e8c81c834f20d9507e3a98528a83b009c069816ca837035406482eaa6b74d6c4145381a702149a383c6d90e0d3bbe777819d1d05396e0ca81971cb550660cd8e90a82f0b1c11a825ca82b10e42f88bb2a8270b04a05541180aa02eaa07cbcf177a0f5c5d6540d8ce2099443591f506a508ee11d823d0dad502e116825ca81316bc0668500a5db0ef4976540788d650162c19394a807024425d876ea8030ae40ed8772a7ff089412153fd88de11ec76053fb83ce06429fcc6e90e654fde08593f583c203929f9c58909221caa9f8c1e301c94fbe15f82eaa7db131c27f53eba08e0afc82d53e9805e4efc872814ca7cf19cc9d453e58c8e4f8e86d902f0c0e432a9f0c6490bf64f7e87f8704a7bb0d841c7454d8a3615341e486d6a7b7103c019432180d60c828bec58b22f917e62f085f8a7b3016c9694e5d88e611bc72e53d786c20b648855341a682198a9eac6b327a71d4443c432180de156218cc3190d820c829e8c473014148b613f922ca79f10dc7ad4e6f8c0e39ba8e4c2ad239148b604f876b24594f360e88115030d4f2e41a8882a793025c16480e4a78f0b3412d53c5877a015425083faa27f018c89f53c380b600ca9e0c227050648b29dfc5e9277b1bf436b53bb85ca19fc05682a28f730aac16e87b924594ee60f2812502e94e262698422a3b313349c44161839647640b053b785360bc608080ba85d30bc406782e8a76b0dd487390ef0e694ece2c880b503894ec61618386a7574eac1d853af8e424e9c2cb8819275b43b4398533b86ce4cea9d5d2db0bb52be657c836319a54ea62ef85f4a74f142429453a58c1a1f8441d539d8a124e729d1c597241e4e862dd939f906a226a9ced20f0a52207444b539b8e761caa9ccc58726694e5e2c38534a72b14642b35393823e06429c8c6870e654e3e289919ca71b144c29a537786b64dda9c5c1030a014e261e2841ea70f17cc9c2c837109d0ff69c0852e87e70fcc00e83fca707040c05d53819042220a9bfc7390e554df62c085130a6d4d0e3369342a6f7206c41e85f30d86149a9b1c66b26c54de6289853aa6ef0dac1ab53758dfe156a9b9c6ff06714dc62888538a6df1cf42e8536d90ce212c333536b8a2214da9b4c2f9061d4d9e2c99190a6cb164c2b353638d0e19929b0c73d04260eb29afc84510114d7643d8708a6b7207429453598dc21c229abc2c907054d5643a85290d7e1c229a9c4e126a319d4240533d8aea4cf29a7c84510d54d36294852702620f440e284ad03e213642e0534b8a2615929a4d221071d0846108820b01c94d1e0a4831085170b641455345845e09c299fc09101164cfa9a1c091011e4cda9a0c875109d4cfe2708480a67b0234045836303f606aa99dc1f107594ce643a8708a66f178433353358e7a1caa906c2c924194cce04980ff01c945962c8916501ca024c0e053318b0615aa997c05501711fe63b287f89d6703d407480f31d65496e206925b00f549ce0f1810d24e54cb6076847700861d32995c58b03894ca682e9327885a416a766ced70c0e3b32992c4cb0d3516ae2d585190ac94c8e0f2812503214c8633f84aaa63f0344067869c8bb3176439385d2a63b04ac0c8531b83ca05b298cc38b039a48da98bc5190afe168c2b25315823e07740d88190a627) (q (ReplayFast.packedGroup 6 0x8940358e0d01b6036402f873d0e72172ca3f8e151c4e072c07c82ad114238dc1c28315049a1ec43b988a9114e1aa48d048a1855a072c02f83170716093445091b6a97f1d5c8ca54bd804a005429994bb8b120fd2a5bc0691c5d38660348e2f084e03740658e1909fd1f1e3d487c69c3344f4791948f296e3862a5cc2ad044a0a1c70fc74d014610143b387b1049d3866184846d0b92171c2e1842701b6032c037806b00d2017c0118e471c1a385470d8e3f0396011c39594b30cfe127472682eb04e2380425c8e271c3e03ac70c874c9c3f01b403482ad0556387aa5bc499227a4444a474e1984fe0a1c70c548da926523432954b5893213fa725c27f0e9937fe72584771bfd52ce06e80cb091613faa58c705275b4eb443854ad81b2032c0378219043e064c0db8389111e3b3aa51c06f00da40a2a48d0c50876432a89ec119123d3c8e0378f190232247c79884311e463c7c03585c91dca524477c4f3180d2381278bc74b10e1235e2139474823316c408c4637885638f22dfc5e10cda17d208cc5bf084e03740658503023105462c681508c131b44365855682a3008400a9107029904664f080691c9d045e156805f0ee21ddca398743237a18243028117023209343a5815110e21c1446b45bf9e2e18ec31b8f3113c2109ca51919510f620d42df85b90aea0c2489e54a78bbe17ca8e7c09110dd44f607880dd01b6032c036806b0a063db4815900f02f6072c01d822500ee48dc3ac8389239e44f4177905ea27b01b4815806b1eda0ab442c824f062a44f2a51d48912755276036902b055a01ac7b680d9019605ec7f68219043e064c0db8389111a3b62a49c6fb29253c5e4f0842701ba032c0378f170a06431278bc43313c2109c06e80cb0a06434a31bc9e1084e037406594a70c6e10cc2818f208c6f278421380dd019601bc78b46338c6e1b2c3194f178a063c5aa4cc58d26d53cc64f0842701ba032c7984f7d9e8e05ec7ec4f318a06420a747c025002a0fe24f0c06f2946278483c4e859d0a3df40cd8e8e9d0b06740ca8e8493c352b421b843b09c65264798949d291203640658219043e06e41d289e10e553cc6a4c94ad294601bc0358f3102f23d8a798d4a300de3c6277bc17b1dc927a6037806b1e6205e477b49e18cd227a44f789e10bc2513c8ca54af8dc21cc20b0c31705720582a56c06f294652ae0348e46a95319fc05a84aca947528ca53d489084e1972a52c397043d528e217843100d239528c8c36b232152862c0872aa4b7206c4188f558ae216ea008c011000a496a0aac4371ea905460aa8151238d440e3398f78868b1be41a29102a9375274a4d549f80de01a4729843121915276037806b08623d8c0bd8feaa937232ca4cc4e311a5525e37c834328f1523637b9492a27b0364037806b1eda431418b8607214a44f486a5489a9125232a4acf371c3605ec7e2549380de01ac2888556a91b52341a3806b1ee2523c06c80cb043e3fcca48c17b115d418e9789062a91f01a4729548b80d601bca45548da912421aa45c5591231522606e80d900de01ac2d786f7290f14642ab416384a61e1c0b14fdb82f63f6aa42d3ad105d520e1b7918329030e34a3bc7ed1139458ea3b9162a8ff036c06582eea8fb1614395547b915e24640ac88f2a8f301b403582f9067551de412882ea8eb03740658502a8e70ab443f4007800e093a8bdc1d103a645eaa38d179071d51be2c281c4a8bb0aec127528980925172402c46107be1fcc402522d81c2034410f51d181a24a223dfc113033606223cad19b04b5003e1a7827f0f2a061c001800f24591e563ca91d10f7e1da41348005013d48b6155922ca8db074408a8162a8d7018c0ec8776a8d303fc0d980b6a8cf146ca32c3cd0dad518e06580c9077e016401954618566094aa2fc1b5272516ae2c184650b55517607e8080a8b707fca2cd3492329515e40e87e6a8ab174419090f6a8a7219c4258660a8a301ac0b7802701c9513e439883d0be551363718704a8971444a24c6ff0dad50f633c943ca55b1164956845ca88f012c04154458a2a0fdaa21c3d9288317842f9543f8b16175aa1ec3d70c9a17ca426c84d0cc150ee33985710c9650e61ec937aa73b15c49ce543786ca19f404e8867101a1212a1ac6ff0aa14e1e33986870bc24e1c330542985fa050c18854218d0e17e42f0883b108a1982a0dc6850bca19829aac67f016a0a8a940c01925014ce61b793dca5a30eac16a86b290bf20dc42f51658dea440e39d87129e4f3c9c47f50398132024c015801707f212927acc579026a4e9a739c099012a16142b44e6d9eb239cc2378e6c9eb311cc23b8f589fff07249684f8d81ae034c04c80950d9a16bc2b64f818daa0c327bcd3cb0b753c9e1a8903901aa034c1c34ef389ea176a776c14d06193ba687687329dc704c429646c98d923ac641085269cff15dc48b49a78b2212a24d0c80b125f21cc8ca4351a83a0d1c49f835111fe23c447b892f01aa00a412d83a1072a39fc46e89a111d3269c777834f11d124be049809705460a7c3348937048224bc49288f70bc2192437391009cff3b8c1848093012e02540de81c3074239e639482a286a30d4447f4e65812602542c7814903852596049809512c9396637d91029243161c9b5491b8db20dd41c0435181aa09e406482eb06a123a604980951cca) (ReplayFast.packedGroup 6 0x229c3d288c30eba01bc0369029114605f4098842701ba032c3e288ab09fe036c065806f2766126c175932891870e04001817d02624cac45288aa914f16c41c0800302fa03c410188a580060e04451819d00de3b3a451c19302fa01bc06580150172126c85980cb002a02e424d8589026214f446383d9119922262db89e08ec306743b0486f811e08ac3a1476181d602823a0c025002a161ca5d463781ba032c24e84fe8ba701bc03686fb0c6913a62178636897f05ec25dd2cd00ed028e14380a288034bd4a3f424d8e8213a20ecc2250499055e1ca947e82a3099487041198d12182a08bc753232901ce344836f27f1000e0018427004a008400a80730b12162c2c383f5029a0462039c0730006109c06e80cb09fa125c08b811980de01a47028f19085a3c5208bc0030e52109c03980dd019613f4393815080e7000c08c806f1c3201cc08b8157218a3fac2db891e82af01cc08b8593064201ac4538431138e3db208bc0d9019606e410c4073804200542c585870299000e08c8593064201b4035806902ae12ec4cc8e1900060e0425f8e271c9e383471180fb055a1504451830928d6386c8de8225049a0c5418b8e3700e61d642e8407381b2032ca5288a680072664001806f2946164c03590c520ba3d8c07a84b5055a0764184900d007601cca568feb0b6e2294437407381b2032c037805f0ba2174c39e8217032606dc767808b050e495a001c9990b260c84036806b097e0bb4219843120563db46fc905f061207642a080f30006403c4518073044a5274a3985d108021c3c08b44bb82ae046421380dd019601ac02f8e4b1db2235c25d842d08661d844448ee51e823d6c0798df70612444c79b84ff1e6600ec236849b039e52e473a48898232387c25d47618b260c8406e80cb00da01ac7808f3d204e40bc2a08760897701bc036902900de01ac7b1815700de12ec82e476189fe26344e844bb8232076472588d7084e037406d80cb00de017c01182ad0ec205ec7f591131bee42cc44494b309fe4c8476790c3097609c499688b584fe41223b0c2ad1c9603cc08c81d91db2235c2c9876124c20c54213806f21321d642ea872b072e230c06e80cb09fe19fc45a88d28eb3036c06c873d0709000e25f805f03b2150445180f3055a1dbc89f8759000601da76cc06f0232164c190806b20f2271c7a34e4b823201bc0348e4700d6383470fc5410b26522a4c6c4d91bee0c2424d82a7129e1cac31d870f0e7a27544c690e327a6465270cc06f1e623c642188f1e938f150448c499d8576473a0abc11900d2055c7178999084e0374065806f0a0641e44cc85930642109c035842d1e8e41d42a08df722263df4464499980de52dc83c84312105055e08c8157074651fa450d0b30872432a0b0c42d086642fa0abc593084e055c2ea947f084e51d41ca88a102c2229e2c9832100d601a470a8e4f1c1a16dc2a089c682c312fc2c9832100da01ac02f84311fda40ac7b690a501e205ec2a088a302c12286213947500de0e04a4d90c4870301bca5542ed886210cc86941578e56037406d80d901960e8410f85d125c219fc1764119884e036c791913d1c320e0408c8431085a22840ab88a72106445c2ed48a7884e10c421688a10702037406d80cb133a13fa450d4bd217a170c85c41579c3204647918157227921fe115887e82af0e040ab842d084e037406d80cb00da01ac02f80230e5637dc85e8f5b204e4c9c2e494b301e60ab47f284ff216e072c236867f093a12e41388ecb1332411a0abc433085a10c4213806d00d6017c012801521a640ac85c90831eda417c395830901e63a3c80783f7291a00ec236867f09423b64143815729710466791913d1c320e0408c94a300de524421380db00d6017c012801520f23d8c862843701ea42cca5e83090bb6403401d8e8f0e56445c1fb948d20ba11b49f9867f09420ab48618ecf096253023b1c2b30ec5046670c806b00de3d8c89e8f23114e17247f5817b01e241e408c8e1f238a228270fc06b00de3d8c2e48feb039605ec078806d2052036c06c875f0f4e081c1c492f120ba21641c58315070a42626fbc0dd019652d24ced11f05d5266601b8e4a916b0b6445a48a992660b6448148a780de43221c0c73d0702229c037947f20b9229e39e80db0862229c2e3947f20bd229e83190d08703109c06e80cb00da01ac02f80f3070210c421688a71152421c85e90d11ee20c242e784ff20223fcc236849b0076072ca5c8edc91531cf406d80d900d6172c2e38fed1eda216418a8317070a4292453d02d0b8e40aa1c0c06f20f2528c1c0806f11430c24806438189b61ce439e806f0702387c11282ad01e62164450886f1152229c327919521de460a26dc06f00d63d8a1c0c7390e7a0e0484b8df71332267432784daa12f01bc70fd0c90b963faa6fbc73d01b60364037806b071637dc1c2831510b23d8a6fbd0970b8e426a26dc999133a4654370868b27590e0639c873d00de10eca4f84b709b637dc2e5899913de3fac1c583809c3344f4791806f00d2386470f8e46a9830a1c0ab874c9c3f52dc03780692292523c21380db00da01ac02f8025002a38347118e4f1caa10a42598e3f297a0c2470d82252982176c747872b222e0fdca468e2708da128433f80fb055a380402082871c3e055e45a8157129d530603680691c46)))) (q (q (ReplayFast.packedGroup 6 0x177c31e867328554fe68dd93f790ba1ac29f3c6e90d121cc29d7d3af1b614f2e37b8550a76b1bd431753af8d1236b29d6c6870d1e374a9d2c6870d1e36ba4e8c51d0dad0bb617689d0a6eb43b4907536d8a3a05a49ba535d81f6496299fc66d1a754cb606f821e8eaf1d5c38448cb8d0e19244655329a41e4e7c7aa532787b2455298dc6390c62194420e531989ea1742986d0ed25294bfe34391a0a5c3016c25643ed87da12b2966c84b11321cca95ad34921cd4aae43a9194a52b1a249fc529183f60572930c6730e45495e2f091aea4634e142fa51cf8cd637928e0c3d927c146be3709100a2d70afc177515f90e61c128a4c1f914ad42d636d90b4a27f192c816513d83f606a2888c4450c721952868c0fb05bd4326343891aa18719ac3368da8a16b19b485a50bd862e406a85ac5e126d942c66f586731bc512fe07884be801f0abc007509b8af650da84bc6ed276922060768880916b18f445a475b8c7e1d6a08cc6e90231420608280849d2719b4a104e119c223a4a1acc35d06b1418e0329400a0931bac9d75047899250223a4c0f50e91392e3368e4a93d313644f448a182164c32051c041014521be032886e89d310cc274416182c2228281cc589207140b63369442a023043c9f6500f85864fda806c50922d53ed633a933e90db05f49484269856a09a23bdc17d0ef50c9601b886c846f08dc1924461896211823b0c03f0ec13ece2c894a89f1b1bdc7c64faf83be05ba2fcc66d0bf13e76335941a9f3318f49f34f8986de460a7bfc571274d3df6092931a9ecb040c955485781d2215a7b0c7392531001e30380069e63135c16580e49e5713842dc4f2385aa0eba78fc75321d53c66109943e9e0308b412d407180e20f4422b4ee58a264e5a76ec2c104c10c96192825e9db308b412f4e8f8ce617ca742c0e9014248c403d4e538daa0cea008c17d00724c62003c011000d2c26115946095f32be41ad835f16113936840908d0cbe40ea725c3db0bf1362e6c58e4b0cea19cc6c44e4b9b16378433c8d929b1719ac337866d1b15055e0ab94191efd387e2c385369c332a6c53d83db1509271e32589c69bf31bfc37e84209bef19cc9f385f50bc2363a6efc64b0c8a193c6ef49e98862228a4f0cbbb0c862ed2176c2ed2291274672a82ed85da52424e4cbb3138f193c5fa49b787b60f645d54999845e09224c6c5130acd252e0f4939291af17ac01948cb8dc252c2463c3bd258911861db846f08c1231611a915e918704948dc469985f2519a34bc69701c61a6245ac5df27ce1a249d248ab84324cd410b489f810a020c068801d0839222633c85f28eb71b8c2ef944f0e09136e33c910082ab181ca2e405f81ba036c34d400381ba032c035842702aa017c3ad84311eda140c02f81550006109c035875b085a3d6c2188f6d09b639d409888891e6606740be932b11552226213875b00d610c47b6842d1eb637dc889475b80d601a470647598b2207123a0c2f90621170e2c6853a880b06cc05c44038ce61ac21c0c73121de1c220aed3cb0b81017e02f88b50005055e0ce81951d11017e001811102aa04c4213806912960e0470a81cb00be12cc20284030972393c46788c902be3934a4987830eb6231c3b28e3f07aa01144628761091a380202fc94b00d2000c1c0889f1c2a01b471188c302aa055c18a83171c6e017c0348e1502aa109c7278429111238fc46587410eb2176a02fc1cb00da01a4711811101ba036402f92ff1c4e0ab407b80c7227e1e9c29f8541291e16bc06d80d90b62170a0abc89f039601a40368e230222109c06d80cb00be05743c181570f9603e407580f71c9e380471384db1c7e0ed4022886f1c4a0a3c175415780da01a471182ad0572389c0ab8e368703109c03481550702393c21488d71c7d0e064a58155084e037406583810a0525561c985c1106a1faa1c0c0690b920c841c08e52929701a44618155000604c421380d9019605dc70a894b1c7e10a42158e4f1caa229c10f85cd0b9214f41908e530a8226dc1ec89c89297109c46bc00302624df474748c3800601a445787ab02f238ba3d5c06b1e8d170e95a820689b7037406592948803121c27f43818a8223220aac06f20f2100403785c320ba055400184db07011d6e0128015090e4df41fa44db89b604440bc8039084e528c3e2875b23823a3c291813a89770a1c25d87670f564ffa25dc287013d05561c08003080212ec0aa88b582f222ba31bc2d906c20e4a0aac06f00d605547b044bb8b8601bc098842701ba036c06580232652235c2e6853d097618dc27f867f04e222d44aa894b07b242ca45ac06f116a3b3a453c3470cb912ee21384ba9147228c21b8439218d228e858843b2169170e06d91168977037406591130a0510060018381080204c44f488ae880301bc03585c3080212ec0e58f62897701bc8628381000605f40788039097622262d888888803170c00180d900de00840c98195080206447da44018006064c1c0843711461002452c5830951228e06c8021032110060ca819302fa03c403780cb00da01ac02f80151d0a3e247ce8f2b1f5e02e40e5849f092612847d98401012212c47cc87c5055a46ba2a1c6e50a86209c9ae45c39146072c035806f039e3d941c0800302fa04c421388d72222170c4528637038a22aa451c42701ba032c28183810006) (ReplayFast.packedGroup 6 0x164499049e193c22ee2af6c5850ac957ae0938556abd30dac94a55e780d603641c18334abcb02a40e055e389be4d42af0c5210acd39fe36c8e7eabbf162c99a55dd802a0094034806f07f61152aedc51f08d55766269845aabaf1ce48c755d589161caaae9c6fb0c6157462ab92e50aa152ce22d94b32245573e32e9088ab9b098cae5c45f0ccd572606780cd0709571e32e862eab8b0ef421055c38bc21982ae0c6411bd156fe3268649177156f63248f23a5fe55541b38f22ab7705647a355b98dfa18c2a00c6db280156861ed95a0ab671cf4ad953f7907a4fdaadbc73d2b6b084c2c585daa2a3454480555b38d021caaad8c6eb242a1cc2ad7c349061556b637586ed196956ae1a383acab5351dc39955a78e420dbc8f0944ca3331bd439c9198ab4b1ce477955a386de224494a43198a8e181c18c55a187b23532acfc63d0d0a09f2acec58f0a6d51d636c9474ab371b4428a9516ab331bec36b88d78bd2235aacbd4ff006556561f4853aab2700c41245215a42a1512745c6871d151d5e3708756ab230abc07d91b0a1ff19b487f558f80b64af2a56c51b0bd253c2725c3db2986392a745c64904f90a06a0f919484fb19ec36d827d101621aca56885d108a1acc13d957a84fb09f442e883d23763a2c140957a909f213cabd50ff8e0a43fc745557d907a206c745957d0a5155fe1a4830c9dd35084725485b9dd2216aa69c3432afd20ae1b7838c8b430dbc34394d2818f031c41585a0ab1b0d0c3289126ab1719b432594e0ab130514ac3c0b10eb1561641b8f989003200442155838ca24772ac0c73b068e4a629d0d3a10e6955fe0a4830caafb04c490f52a986c24aa499c541b89c20572918c241061509f62f086b304fa0a14918957a98bf202c3f2941a98bb317433586710cda317aa42c6eb0d0e52142dd52cda59a55ee2f08662aaf344cca20486590ca1ad2abbc2d921c6559c1c6557590be1ad27a1c1591e8555ce08281c4a87750ec9fb542590ce1784a12546789de519a6cbcca914fe05646cb5571a6061092ab7c6db295955b6a1085faaad70b3c3ca556981a216ba878d0f10e11559e3a887e8aacb038427e5563825205c28b1d1630b7155860708500aabf0b645cd555d82ee16eaaadc6f72ab30d0c38b55578a361b5aaaac6872a35554e22f83d1094555461a191749eab07fc7aa554f8e7655361a38718aa971a1ca26554985b21acaaa3c5771b0555165b0954385b22e7aaa0c22d0c6949964059264aa7f133c235553b8df654eaa9ec41508b554ee20a8634a8370b641c95159a2b21c229a0d3410e093c5e36c86e30bca3c5ca0d5539822e14aaa9bd297221d54d623284a2aa67133c2d755318ae214baa97d0d31fea16dc86c552d8bca1a1433149178db2245aa95c1492a53163c29e55279fc242942db90a8a60b025498255258dce1b946415523843e07023d1c1bf038603fc10f4203857e09c209cc1390f46080aa57c3bf08d52cae34394ae96432c845955521841e0ebaa8fc6cd0e215206a408732aa3b19ac3388c56aa374f548ca55198d12190c35855178c6a18c4a8ac4d50839544ea26836f2901544634386612a1f1af4399550d90161f941c9448189c20274240550b8b2e465aa84c4070231541e2ba85731649541628893ca9bc33784324864f1ac137866f0864d1acd3176a8286770ce63172a82cde10cf63192a81c16d0ab544f62ba913caa030dbc90754ff8dfa17ac36b54fb8da21b34a7d54fd89ba16e2a7dc2570c7153e62828708a9ef0f4429d54f580b20fdaa79cd410aea2c524ddc6d9137553c637d86d6a9b319b4a6c54efa9de2ca42b98b40a9df15ec2ba8d84a30f461c1c74d7f9afe15cc2ba8b22a9db15ec55c4d7f9afe15ec59c54eb8b02144ca74c05b00ae14eaa73c36f2215539633693df2881538e33d880aa9c30f64a208eb19d62210a8c9c591232535261ed83d91a91537e1ec8526a9bb016c1fc54db87b64deaa6cc6711859530ea618842a9af165c39854d58aee219a3f0c7e110e1482e2ef86e32415534ea40944ca9a31bf419d53298b2e4ca2a5ec51928694e0636e9380a8cb1b7432689a09b131bec20a85509adf19348164c438dc652f2620c3cb28c92c863368b2096572cac33d867918852cae62e867d1b112c86338866f18812c7e5908d6f163e15cc5954d6f8aea15ec6b74b218aee15c42bc8b20a99f2ccc2bd8d74a99b07ec8f254cb86de0e3aa64c2d50541531e26285d0a98b222487f9194a987208429754c1879a17b2a5ec63f0e09496e2cb925b1efd52ee37d862ea973165c7bc54b7878a133423554b5a14a42642149090a967114c027845aa3c3478444e54b18f321f92a56c5e10cda52ae89985f4a8a717843369452a953131428154a58dea18e2a51c1fb03ee2a32a4fc6fb0c7152769cf85b8a93719243268b1aa2934524586549181c20e12504c1fb141151fe0fb947ea91f19243258d68909f213c41b9440a91b4c542ea548b86d24ad2a3fc36f256951d63728916a8e70b24a35c1e7070550063399400a8cf13dc072546183e20e3aa2ec51b006548ee91d8708a66f19b499b544f89b23ecaa26c6ed06de1ccaa21c6bd0e094d362c8887310f6206c41a934ca86f1bec2a854219042210a955c64327ce4aac44b541b8c865132a0cc6890c864682a04c10d0a05500632489a0a7ff)) (q (ReplayFast.packedGroup 6 0xd52b6dc1e903215b660f68172adaf023c0468e7c8f73089c13d87b894fb29f46be8159194d5b5601783f6a363023c155827b23612c3e0f8873d0b0e01fc2ed4a079676281c0ff8b0eada71ce42ed4235846a0b1c12d51db823a476c0b656d19e025b3e02696cd819e448a3d1c7a303cb077c0df4125824a0792266c17302e2033400c8080878b13341e28424961749ec52ac2f90682015c1864a0194aa07fc0fd8a0094ab29540fc8b0aa22b0b1492f9114ad97018c032831e88c31ac423093e8ad9304740b856c783d605caa63c5a5298e1592953c6e3254d5b1639c91dc9ef315d47bc47178dee1c5ab61c5792d8304d429756bfa8ee5132140c509050152ae36d87070d7a52aab5ec14922e95aee7be855aad731b442b3856b079a54faa65c36329955ade36a86cf0aa95ad60a4937c92371a24321891aad671a1c9fb85bea5a31a249d496a9107a0d9c42e92d0a9a70be4a6956b19a1e0dd465b55c3a7220d9cae156afa1ca14d2ac8c4b503b65642b56c37b0751092e1b3824b066d5aae4248898ad534a548f78f98ad4f0d048ba56a586be202a4d0c6d906be15ec4d056a386824bcab50c0fb096a46c2b27c5e11082212cb2785f4a7f31b642bd836313414e2e9fc8660891b12349c54731906222542dc86a50e61509636d9424ad3f2ed45db868517715a76303860120f51d3e376874f23055a6e8bb8526ad3307740c856978cfe0ba2478c09701260a7c4785695873e1caa4c6c581131950ee271867328753cde0bd8f36ad27406418b906cad2301bc0358f330a823faab47c6eb0e9e483a8fdc8c92911094e8de82529fb715cc4054f49822214342a24e319e923f6c71840778982089403b4f2b8ae63caa03cd1fb00f142ee21690ba9193165c464568d8b2e25a2899d133111153e62b894f8a7a74f4c3824e1782f205dc70b568b80da01acb44c6d30d960ceab43c2f30e95507ea0f8704ad0b0bd41b4831aac9f4e341208263054157be40d9154abc31bf4a3c55c385aa0eaa878c62b21e144f61b1913ca633162498c48b58dd222d2ad2c5852c9d55ee05a95eea8831624ad253e98cda570a9c6c66d2af53c6639e8f1881db19b4a2040a381da028a7dac5731f6940c62bf9030a2f71614af051038b024e327d7c11d1f5d221601893e8897703a425d47cb8db6440a3a2c0630f95129e0e4917a894b02343a24155894e1ca425240778c0e22140aa400580ee00141275683809a4622a71c6db29c54e7e2dc939f0e695a0617282e301c9454e02c9153029959fe0258080acfb1b9438243f580b20fd2b3dc2fd061959e612085faa6934d24382567783f615d42dd4f099e1238bc0bc8f46aceb0a9c15282e304ed3fee04a80931ff559ce1b59480ace3024c04c84aaac57025404c856a82c3058471f962b1ca959be2ab963b0aa959b60b4833aac335844b0c566b86d20e32b34c0fd0175003e076800eaccf1b4c36583388c5318a436b566584264caa51cc36b1471598e0f78382acc31bf431a54758ae651d20f0d35703c2079c0e0565f819e4cb2aabc6ff2aad224e2cb88929b8f27b46e35001838a070409f9000aa470be49df503384ca4dda818c5a32729274637d89d0a00302540194d8583c24b0c10f4d759b0a368c2b98d749b0b15c42bb8d849c2338448184ea59c2240c475282871ff13fee06480d32a453bde04c8ef69d6b401c82b82871d893a5674a90331d6a0a0c8004e959d2a09ec1438eaa9d2b3a5413f8ffaacbb0dbc1b58c02acb75844a245659970e15dc5c44c2b984e15c461547bd8f7a15a4b2bc4c90b5d59562b885c0aca7164c9ca4d2f8ae215cc69742e78192035417356518216087ab27c13f031e070aaf0c18f2bc1512628c9448ac9b4a1c2b4564b84ca0d4ab24c04f0105591e1849088aacb0334ab241e583ca05bab22c22f04e93bde1df80329c0b4a7477c8ef71c09590e088815ea53b4a74706817d1e654a760bb81791c293ec67f28e3f20b63c5494e8fb0ac830b2413b563f86760cdc0f5816eac7b0b3412e5533aa6615aab1dc4d3083d58e67fa8e5520ca3dcc42c902e8317062c0df81df025d58de36c89a0ac6b0d6c1b5838eac670d6c904563185f25122b17c35d241158b623384a2867b0cf419a562b8856391ab14c5852c51421e843872f211558a6290818f2c5254fc2b556298b0a57b42b3846b031e44e2b13c18d0acd5896afd8f0e991b1bf4b0886d698f731ec646562386d631aab10c3bd2c294936b07924d16dd587e82b900704f6410ab0ec33b2c3704a436b56198dfe2742b0bc13f0065585617d82fd0065584617f9610abcf01b406d95e6a49f015492756138a3257b286cd0db21561cbc86c5611860200cab07c36f06ea2e0aaf8c003121143c6167825ca0ff1b84878434fa09a42ac1a78fc087031b841c04fa3abe21e8a646cce106ea32323a4d08320fe406483690791c5e422c7d182bb0c0e074c3a4560d831e15aab05c36b06b61cd49128356ac1350a418882fb0065581e1b4835b256958160a48312ac071bfc28e83010dad58062c790e50066050429b55ff86260c4417c8348934f02d44d355fd8daa0cda925c36b249557ee7a881791c6d06ee0dd872aabf3334c1ba8c8098f70dbc1b58c7aabef16140c6856aabeb162c9bf41218242048c36b55ad8dc256b2af9c1e30b5d57c60f181beabdf) (q (ReplayFast.packedGroup 6 0x32241b7836b18ed335eb2e8c0506ea303a642cc8506ea335a078c0f123ed123e24792f49e2705ac730c6ff0aa9397e2c296269cbb397478947458e8a3c7423b8e608e8b11ec2378e5e822304443a2476d80b60fea273c76d09cd4a461b19290947717344454a39947228eab98d7332e6131ce1b5836f18e55cd62b8857515695cceb9981ff03f22abab99cb9f03ee2ae2b98ca1f142a07ec4f9572f84ba0cfab3fc1092cfd588e1b79622ae5b0d8c1ad8af4986f30dc2bc8acaae5710c42148e40ae5310d48625727820e0212b92c51129e15c8e3728e7ea83715cca0d516d91061e740d441c9a1ce45b4870415782ae0722b8fc72313cb1fb4b1a48dd924a279446e57198e4e3feab26c343224d3bfe141827f1dfd514e2bf872aa7af1b6ca294f8d8d9e1b4c3174eef8cee4f5a483cfd702f63d12451c1791e0d220601b8880886718ec21988a291bb237449f48ff8df203540648093012e0d0c17797190e25237646e86f90c760d0cb26871291bb23fcb918f8d2e4a237447b890701aa034c1b4837d2e3e5c9c1848eeeae4f034c0648216ae3f0354b9180d306fa241c47b836901925c7ab92c8f7120e035406980c9260a0c241be88ff06d25c7e177971f11e14c160498095037a034c064821f0b164c127c6c63b2c9a3e34389564d81ae034c04c80952c995c8e31d83451e4d5c8606a80d307054a462ba9290ae3f024c04b8ea49f1b026404a86cd1f1a5c762bf856aae37035406b869e9e431ffc79057198e4a0a8ab26c7270e725932b8bc66f0af6202ab8ac02f0a3e4cc4b6dd6db0ac935be3268d6e96672ccc2b88b40965b15d42b88b2ca70f12b425483d108be4e1ab89c2a5020202e2b88c66b122d56a61b595a92c695c3e1b2857510155c361ed80ecae1749dc1d857098d0e5c029f0c67327c15c1e32a845a8a1f084c2ea40138a1e004a8dfd1bf0be51fde156824e8fe31fdc3f8570589364cbab81c6730bbe50aaabcc66d2af14d263739348aba71bf419f549faba6527c20a865cae031bb41ba835f1de95bfe9c891ef0b7d4d062f286850c864d02a64c35b06d243841c6826329915bf61b4910b86b6442ab27c2d52c9d5beeaf595d0adf30164aff56f7859a1e52b7ac12100655bce19b833b03d65874a25816e92974cc44a58564ade34dec8af56ef848a1a0295fc01b257d586602880bcaaeb0d841c651c585f60c2a705d61900651f1eaba85fa8557018403180671c15090e07982ab044e00ec13d82dd0f8e090a102c5b7040906960d291c4a42b1bac90a8734ad5f1424375920f0b2e485209cc111039604e2b34c58f2d5d4f7e02496689adf4f7c6b756ed9242161cb6fc0590a6957f61ba82f506a54fbe26b91fe8f531ebc3d48242a7a7047c0918566a5b7163c29d51058c7a1a24374915a9e6f1b34afe4c8999b60dd464440078982001a790c1cd01f21de2778c2cb04ed22463358ef110961984a8886b911213bc644c88670d6e1cca704c4c708452c3e2c6853c91c30f5c44448df8ba204342ea488d8dba15e440546b5803a02020e4ce631de2065c77c41c781362fd4600863d17f503169e986b48137026c5f9864317dd026e31f864917f101e69be8149161e4df4790809b0ebe01e41c485b1018a09e4b7680eb0082027c3b487a7040a071c0e49393220903165878f2101361d7c06296eb11191d7e717817b1e8d03162d8838901d62c3c03c81f10e7a161c2ed85d51e42026c062804111be0a0c0878f370ebe05ec9f78e248ebf1d7c9f78e088ebf0e247a3839500f63d443af81cd2dbd237e07588df11c2027c96d87690f4e08140e681cb1ea1031604d8f2100f22c3c1c485b123c603140f8873d07625bae184937c9e6f07c4587937d1e42026c39e85870bb6175403c96eb1e6d5bb6184888cadd7109c26481a29e6f478c39e81f1071216c41d88309018b0314446cf371c3503160759283111a1da406296df8f4e08128f1cf4102f6389a04dd6b5013607c48f1937ca5d300ac1fb51e38b0e1cf42ea8531129615aa796c037008238720afc11502bd026e2c3873d03e2175403c809b0ac207044f94f218b0e4df40f8873d0baa04740f685a302dd3c6e11d827092b308ec13b44bf9e4210c478d4207839612fa03cc1f10e7a065c0ce80791de2161c4ac41a5a3c60b7203cc5870e7a07c42ea819312965b7c03c842701d62c3c0cb81a50992068c1c485b1076248fc8828f2d0396081c3d2875d25d2384ab74c7030cb95b961c380cf09fd4416709817b1e5925662ea855f0a6d06960f8873d0b0e175439e81f10b0e5b7c03c842709920ebc0d1c72b093226d203cc19703262c3c0f8873d0712161c2d896e50baa050c0d183ad0682252c972807883475b940a196df273212642c3873d03e217542648197161e16c40d189b5076206944ac49b5821e13fa4acc389247e01e20d2c19327f5068e2c3873d03e25b942ea81ef02865b7c9cc849903262c3c225939303e21cf42ea8197071216c40d1807903de1cf403591b902da451c1d896a325b60a644da809d12b1068e39e81f10baa0d9c33485930346069488256e7887e231a03cc0eb1c263cb401b81cb02f601e41034c398cee19cc61c56e59c3e07c40ce81970e7a161c2ea855f1de104a60948174adc71314a5756e188be1592b6fc1f10e7a5b762c385daadab0064b6a435585ea) (ReplayFast.packedGroup 6 0x143e39e850e881712cc20551738cfe45ca148c291230956562c69594891b131424644d189a2494a98cc73926314d2e2c0934aaddb06dcbc256d781165b5ab41c5112dd958b60819704910b00ac4425111a222197234cc6ff0d3158a603496828d931b74364561d86025872966c66d259955de1b09576a9c315c4a7055118cd65442240c57509014c6e37a931aac430064b144e4b8aee392aa7fc5832c593bce2c48ef2a6a715cc9a9484f8cda213a8c4c2ff29fd231e89888c70951101607f840483a3015c8c4415f83a2057aa21c657294a1972251c5890bb61c942514401898a10029e4c1e72791394e3668e529c8f5cdc72390b2a87b161c39c85d08283051c0a088d6a7b71cecb10521f88a2113c7d94a5ba43e17ea504ca0903f207fc5884a099412296a910c57307b65bc2419d3db106220cc41e8875288650f2400d63524424d6221ec80108795f1e2ef974f0c7a5084bb757c58b2e4e7abe1c36926b55f062cb9476a7e305649f857bf892e4bd2bdec59706ea47c2bdcc1592f71141628290ea9de308bc7784f498b1e4bda0c1c13503050806344885a826f142437285710e1253e4439887110f6206c4128835274e45542a28f490b7201140e58177026e03e43be8200af77117495c845aa2cb19448b2576583c65d92bdcc37505ea5a3aa3bc1fb28ed5dce33a9772a757095c11f535b85ea45c296ac6dd26b504a609492d50a6d4d8639e858b27564d829ead3d50e095ede0fb9634a9b715dca6d4eb78dba3adaa0fc135283d143e2c5850eaf6b0d9433b8828af67132c80157b186c620a2a9bd537272d3c7e2bc81351e3e4e9abd7c1f721d64884b1a54779f1251dca6557ad813a06aa862c1591cd5391e72390c4a9d7144ca7592bcaf57237c27f85d09bd319acaaa4de79bce37a43478dea9bcf1a1c3448de6920f241c71457a98996140a3d4c225050e01043d457a78df6155abd2c33d02d9397e336867b186116b62d68e5eaf471b6c36e8d50af4317ac13b56ab8bbe4f9cb558118a7ef19cc34393f701d9216e42d86b0af3f1a2442f51fd811e47f2bcec5130b4640c498b83bf2646154aa9bc5d12a6e17527e4c557023a574279dc1591ea10b0e16182eb019a4ec2710cfc91e7605ec710579b86864bcab10c34706161b3c38a530da61a20eaae5c5df2edd56ae17a8868a9fb164c9f349e586d626ec9ac875710fa16d44f254358d8a572a430c36b241d1cde4308736a7b715cca7e523782f6072c91b4af38e7656aa564ce61286a05a49ed4ac795e62b241ad8ac695e70d841ae8af2a81f0d941af8c229c7b01bcb1043fd8dba0ff271dce3d08e638ea7abce6d1ead26de4db940f17815e66981841caf2f006c016814ca5c7033c971579580620fe2a07d40f136e0f545d95793828a04fc46b50a180b24b4a4dbc9b7281d3fe623b8b5b050e09fc7fc447788f611dc8505791a3de03b2bc7c68727195e3602b805303855e2e132952ca8bb048ca2e5789898e1562bc3c663285a0d4aacbc2f92a46565abc2c0ff2f07014405c5781a6061082bbfd6150dad320e9258c82aefb5df431e864517655df65da864b17dd57063208bf29bbf27846ef95c10c8f19343238ddcab83377c6f28ddf2b81470633991c0aef700c413a5779805a00641245777809a020abbac35f122d3f167e285f11fc95dce27086b0a84b19b4a12534986d207dc9a45771ac2a0c42bb7c3db1111170e1f885c294ab2954b51576d848e5dae0a28310aed30be41859373048e05a4019576783ee0e3c3f6857b0e4555d60fb9458a7e346540bf878b10f5435eb5192c29d6f15e475b4ffd85b255d275bc13526b5319e6338c5909c2311a757c099099e4fc274bcffd1d6e3a5c13d8eaea0d31c941d5422189ea0882830d06921ae1a9c83050698d4a1aa48345765a28616babb1c6cd0daa0ce2bb0c0df04b9391eb9b84371c8d5d7e33f84fe90bf19cc31e85df0d62217c2f9575d80da5d2243fc2b310fd5d6e3af8fd8aa5b19aca964b0f87d62c3abacd02f062e3dcababc3d108be55eabaac37505ea0564746575384ca0bd41ba835d06a558beb178375030a4d943ab5751862259e61e896788bf309042fc574f8a120f6c2bb8526ae9b0d84a7153f5848e052c1884b33966615e42ba8da2934f19fc4d350358da61b2c19b500385a24fd251cca3906de0dd45224ffd9ffa40d414190029ffb0a1c13f8ffcae971c9c0e2541189265042ba4c22d27855d1e1de841cae8b00f421b807aae870c0c9e1574189fe500c281867f26695cfe11a921905494b3e027912282c704240b144eb855a12cc217860309d6204c3fd87b1259d5cf622886b4a55f12cc21492aea80713fc2c48502a403073ca01412d821e4802095c12b025a18b6312862d0dad18a63118628a9f71114962477385fe53eca7f44c1896e0af43b9440d8982181c2065201858a480235ac1090109102e214840a889b0eec2064163888e1ad4226400b8012002c0b1535d8d524d72b9dc1272c354f0e8ea93c283db07b40b7407b81ea01ea892c04f224913ae07d86af09d521fe047887eadc703ec15d8431000d4f3624396e29dd709ec4284785a8da1e149e646158c2a3baab9cc0a903895cdeb9b8e3f086242e2b9bc429085a393ab13c30b22ea47de02b814c9e3b0dac5c44c7598ea321c1ba8cd898eb0dbc1b58c749913))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40358069070a451c38b891f29125a34464821f03fe388448383171e5d4e160fd9328a6bb1364062531380de01b49f152a78b0e1742940c66d2af949f633586850d61498e3038f62a3a701b4035834905f2574a736ce6d1ea1431e2ef863d0be542ee10795e4a0f71b6c9ff4f6b8dca1b9c4b44e8786ba0d7c56d49e993d2394485d90c69c93379c8574deb8da61b3c36a86352ad63e326f1c05b262527a64f496f11c913786bf086b0939303b49c293e89123487414f46a58d4a1abc83347f19bc2378ca478dea8c3b1cf42ea45b78b6e56fc4e48bf28b6f30044e38bba80c7018cbbb442b88565ca2258d0bf219610a486943e188f6010c21483b5255e1fc41f043078116024474342938b6e12c213fc6871121018e13f83092da2013489180cf28161bf4064827f045a01a40318613060e2292031c04d22460424031829308a509fe116861d04fd3da636d86dd1b553d9e047808b01223aa2748c0ef01f23a427abc2d915513d4e3248ba69ce3161c29e461d809a448c08480c91ce208b4031861d2da21bf4181806908a61894452461d9ce2013411680690c3a184c181912301922292705d5571c1539c618682f92da139b685485412131122624495d4914b1b5c314c5210a3e00ca311d08b0d5241421e5c3cb2a45130636897d8871739b47ab8e7108f63da2149d6d1009a448c067940b0dfa032411680690c4a1044b0896f50619019e33f822080c70134034844f00ce2374b689123019e502c37e82f92e92018c149811d06123d1a149d6d105f20c34227806711ba013489180cf28160e2cb6886fd00d20be422192772e9247e403f91d326fa188c14985210c510a4e260927b25020a4c4524623889e019c46e804d2246033ca05838b2da201a4116844324ee47e493182770981018eb68804d2246033ca05844f00ce237403482f9088649dc8fc8427029e018c7a98623061a474cbd084c09ea7113c0269123019e502c033806911ba5b4417c86fd2e92148436b4f358bb23c86a938ab880c75b440269123019e502c37e91f924ee49e446e807f00d25d2409086230612050c940846d1fb2018c0e5908b20a23aec84182b101164d72260c6fd1f1a18bc19c974924f61b441848e790a6e0a8c33f9280889b0dbc1b191e487175b44953917484ff01341c5407d98022dac16c8ba880cf01fc13f80671ede01fc953908480cf019c167807c85c300fc0cd93d080cf013411682e124ee3d9c21384432c8e09fc2608ed900ce110c7c6830c80cf3b642fe822d04b60aa48d384b300ce49e49538f351ed63d4c0488f2108993d9e116804d077e498c7b3823504b6038c93d846b092612441514f67845a0134170c2e1071513067b392a720f50e2eb66825c84ff09fc93c8ff484ff109c22197f904fe5b3ca05807d05c31bf4b238443009a53b4317927b0e5219fc36885e924f909fe07c81cb00c608b411a921904b6469c76c80cf05520b3c2fe90652196413485590db0966023c1c586a909820b843fd827904fe5f5ca088edeaff301fc86957d7889a433aa76c04d24f649dc8fc921d05454a9e19796d0a4e315fc39c85190dee168c93885548cc7176c0f185d084f71c1443991bb27aa09ec33147b98dc61a146219341254e4f5443c87b90ea203ec358532f907a46ec40580ed08ea3e7224fc49f265d4d063719340a62315cca7652019b9a165c6df426b84560acc13548a3914638a26c1d3ad1ba91fe6beb8b270aea360a205c40b0ff24c42798c0971e6112c625880f924024a7abfbc1e726395fd606680e10a055f8623c846f0cc143be87390ef289944aebf0912aadeb01a402596f4afe714642aa54cf9bbe194c8444b29a99e15e42bb8b28afe3144c290814ca6bb12dc9ae4eff9dfe398a86ad0d50d4e417abf7d17506fd53fe1f294feafdb043c2814ea7811e022c75357eb8aee0f6ca61976ea2db0d8c8b651e1a3c24a52630c6cf0da618c2623cc471b1a19f46304c478cf619e462357e98cf65f9e33c8b5a91c319042ef88e0afcb5e6431c55798db619ccb5254df8db655e2a1dc64b28751f561b487d4a5d3005c974545986d6516208bc64d022e537abf1c4e325213c4e2d48f12825f05a409757e1ac761822938c5d503be237a8c3c36f230d1d363a69270801f066c007474d86d60dd456f447388e61d32befc511272d1d36258874c91bf237c10b85d4a5db184497654cd8aea5332beec36923c95f6e2ba8916afb304bc46b57d78ae615ec59f57d585de0a7abe9c1fb29954cfe1b483549fe307fcb1a4fd583f658d277dcefb1c2e3cd27e7cfd51f9e1a9c7f84fd58d5e1a947ea47378d0e1cda69fd33f1a7d5f462c9814f0e9d5f3e661866d19955f366a2866d1a8d2a465488a9b0cda2a8a548c6730cd62a62504ca091a7e2cf40fb8a90af972a4c52e81fb14150c8e191837eaf93168ca6397aa8eaf0dac3ab57b38b8245dca985785a062168ca465365830a4d923c3c6cf0daa25623b1c6490c9e33ac1af8b1682bf0d541a9815f0f0e1d8ab9bd6db0ad55cae1ba920eae2b0dd48c155498cee5522a6dc67929b55c1608697b2ad5718f4b5555c183fe2002322c6452b81537e2b894dea9af1baca6b5305868e4c12b78c42f2e5558862339714a20b19cc88240f1839603c2973c1e325cd531e2bf94c683ab07540c45185805a5882007c1d3001d) (ReplayFast.packedGroup 6 0x36406581f1043206e40d8817f28f6243c0a48912921f594ca7c40dd803e000c036806b01ba0e841cd833481bb174c48f88af0006037406c806b00d20d044ea85af1232165c71845d3abe211fc09888af1276007c001806d00d6174c489890f03e20e841cd8335124623cc49989a90c924fc448c490f8ba6244c2c380030e7a22bc49d801f00d601a4bad893325ea19a449195bd1255174e001873d08fe24ec01080150a4605342c582130ba60d0447988fb0baa1d4e2c990968ba7000c010847f002a148c0a682131e5e22ba23fc8af003e000c03580691e120e84702445b8a124b5206dc6731119007eaf8801f1276116c00180db0ba60d0447988af0dce439c439887b1006206c41a891f09b201bc034845907a21d4c48983eb1246243c33c857308fe456422f859326951d4e03580690ae254c42e081f12539174e22d893b003e036c48f84d901b2032c037806b00d222bc22c975b1e121d7c1e882190262052448985712f65036e26c863b0896036c8e988af123e0364065806b00d25d6c3af8705043221ec71088352caa244a06dd1030c76000c1a091330e0a21ec41a88731036247c457806b00d2244c8578571123251ec2e08f7f02fa383200fc93b0006116c26c85d30c7657c427a844b1266243c4578675003e0d04899870510e621e43a886b101b6244ca6d892281b71a0c037806d272e27bc36686d128f618e44b38926803f000c39e80db01b201b40358069003e0ec4784875f0b9a1724098902528aa4e5c48c8e5327e223ca2e9d5f100de01ac499875312320c8430485930ba64aac4934753926601bc03490eb10e620f422c83d112461924076892a88b701bc03495f108b6248caf8893b0ea618ec001873d002a008c499867313621624395892b0cfe178447682492d4644cc880868704f526c6499863b0006243c4d8906b068244cca72892aa0d7000c3d691d311b241ac2bd88732af223ea4d8c06f00d20f4422a49418bf6250433c89b0a3a71b7ca3c91328ea7247caf8893b00de01a422a845b0c76474c489857107a242bc48c91550ea659f28e9c3d107d6248c487867923a6524c49385df2989474e00189192cfa21cc438883d21da17ec12096a311e6246448f972b11f544ce37388f2a15f44cc037806b0a3242bc2c9855b0df623cc49388fb123624ca899c00306822752857c8f3212e23ea84fc37511f541c683c90190c0e422a835c06f00d21c1431d845a93ab5a2c4ea50258006008400a814d0f5b1cf43d650178b26143a7b5c5092b5511c623883109e6705249a386d525b5310e0a493470daa14da4f7d4930ca9279e00180db01961caca1383b0804b0374012867f08d52756001806d00d60d04729963093930e64395496392c60c424e2c309053a59924dfc14d062126f61af888c9353161c001873d01b603640378069003e5154a4985c92e0d213e132884e835f210c04e879d035d25fe284958a92eb0f642ef932728423a3a4b4c003287a112caa649638daa387a4a7c58126f124268ae86cd1c3d22a619f86d50aad2196321894e88e31b5429d421f8b260e02001c8650c76087c00184711266249c48488a923a60d9c97f892a921324ec454c6511211219645488649207056479948a981b601bc036863301ba1a72432c92708e3248c23880db0bfa037434f93130c7a24ca238c963127657c431d821f12060364065870f115e248c2ef886511da11c4884821711b251040fb94890b260c84b48891890cb24cc33980db01960bbc457890300de01ac0348361115225a48f188650fca136441e845507a23a3a238d5f1121e248c49989030c7624ac238835b11f511c633986db00de01a4342932f10ba1ac426c845507a25c0c23889c892e342bc8128603213d258e4b1892292d3240c035806905b2478c31b496392c624ca4b3c06f00da01ac9318f3c92c7000c4848c4310e620f42ef863f1d1e0f4438185fd00de01a432a8458929f1b8c335868527a925063398675135122ee05a87ab8cfe0a9a3a4c6792441172e33c85df2265087e10f85cb2bce22ea2e5c90301b6036418a836f070a41b216bd6931e8d087e03580692eb60b5c06c80cb043e085c83881b10b961d2481889d48e930b5c80b85cb138a41c409881f1120601b403587ab02b225d419a95e106ce279c3a48821274e1c848f089ee8e93226c94a89ee8b971d242e5831501b207c448180db070a41ac0ac880112fd1d262e586e71206032caf8806f00d20c842c992e708b618ec382887121da3e222e5c0d90196085c83881b1043e405caf880dd01b601bc036806912820c8497385cb08aa57749f9869d07061d224a0c0d90196085c83881b1036e04c410f858b03e2405caf8890300da01ac4a083351ca651e4af092f306ce1b7c012870910e621f440d87ed071e4f7438f872112c614bc9d383d1129e15ac2b380672a7d258e12089bf241626f24a0cf6b12d2259c384850910e621f440d87ed274e14ac2bb83d112c6019c4a0863712e141c603580691e1141ae035836f1e89405e06c80cb00d601a4797821702923c22797c06b00d25d6a710c1491f024b6a16bd49705ae57c2464c6f50e290b6e01080152bea053216bc8f31206232432880db01b20e1449980dd0d3e032c177842706de01bc0368069209e41c48358e29202e0b5c16d80069193240c06d80d90196)) (q (ReplayFast.packedGroup 6 0xadc6b084a519321b848ca837510e652fc3eb8593241206142538566894b16148ca887310e21f5c87684a519220dd49049183030a164c9ca8d4f2eaa298a252c6732c6e15c4252837525fe405c6ad44a59926084c39e8f23192d0ade3b181930332333c3b58c991a5646548d094bf05ea4ad4439887d09863a343eb87ed241257f441582b701ee12923b5d19525fe5064439887110fa1f5c3e687ed0dc234a464b95fd10565a1416c88508ec706646758ce519de233c63586ed0ce61c1c2b88ce926264cfc667419983321d8c678835f16391d8e0cc876303324b44987876a919b0dd497f8b188ed733ac6728cef15ea243c1b2919519c6304443c867f19da11fe343876a8333066467885b706ba30fc1ad8d2d19360dd43768d6b1aca355c23f8c9b0dda35ac6b288f30cfe35a434393910ed6226223fc7210e3e1cf48b995a11ad24dec44a9390833316dc9978d61033232446aa837525fe354a0ccd19510e620f4370835d06b61c8438f88ed08fe0dd4a5f8593119a34ac61e8d4b221219fc39e81991ab923361ba94bf0b261c7c8ca88730e424dec1ae835b25fe34a46a48c3b221219fc39e81991ab511fe0c98c7d1872301c466873d08fe325a6b0cd63192a0dd497f8d60a65f33ac6728c6b0dce33bc390919511da21cc671883d265e4d846768e8b08fe30429b0c71f267f084c39e93339e4633b2997cccf26274bfc6764763919e1d8c1af8b1aa61f0dd41af91a116361a1c58c52d198d60d7c570506b84262594835850ea53b4e446b45017a02e52fa93fd3911aa5323e9c88cec9873324464c890f191d244e4898c391ac5333eb118ccf18f9081e01d8206999f588c1ba8cce804b42b48489021200e009484c52759ea238dc0bd8fe0a4e708ec13a526d8db650aa862c09d2189498e2699798a44315d438351fb80b624ba8f1c3d127c1474e2889000a39724bc29b44718a7611c428b8515048e0914019478dae5a1e34667518b923219ac6b046198c32183cb794dff83be05ca6fec0d101c2085a237c1c500aa4eda00ac0151bfe11bc23d8dfca2d74e0c2ed515f8b1e052462195291c3e016ca224fd1a3c63f428acc36903fe51c49ad51338cba43de2db90888f473df43d150e582924392467c8cf19e143a636886d52fc9439636a957e9e635e5c188400380063cc2452c003114918a600186288983000c2604e0b8006382a0e8c00303a105060018140a15f000cb82509f80064f22835c00326c1409600197709d5f000c757500f80065da2801c00328b9235e00188d6a003000cacc4f2f80065e4a564c00315913bde001977e9ddb000cacb4eb180064f0a737c0032e8504b6001812c9ccf000c8014c8d80063232729c0032cd138ee00196809c63000c77b4dfb8006596a6b3c00320013536001960093df000cb0a49e7800658224eac00328cd26c6001926c910b000c44249a98006403a4b4c00326650846001821092cf000c9394941800649fa49dc00324e9039600180e49267000c87b4033800600ca497c00321c924ae00190e888ff03b42df83d1048211fa493c3db14c1248e05982a4923f0d8cbb348f389f60fcc0dccd6b1a9a06e44798d5e923319b43398d66922719ec3398c3c8f1b0d6c1af8b048afb4c3c2b444a78a0e359c2f095aa833302d42c18873269a20f49bd85070d860f442b285f51f66119412097ed054d062617a933f06d23a34253838f022a06640c4878d0af9243e324872107b623b435e86bf1d623a3a47dc67f273522262bb83db0e921af435f8eb1111123ce27090b891db536c8af48d987a2513c2e048d385e60c2a467cceb0c9233ba466cc0722122b82457c67f016a0a923b5c7510ce6593c35945d39932192464d447f9f6655ec45d810f29510f7e3738706873b07fc8f24321826245d216dd1cb05450a66a6d892e84d313642c98f18844f0d6c83d41b99aae56846b2417f85b22d6206cc6372ace5522065d18b0b81027e0ee81b1042d01be1f487d280db01041418227013e1dac134406b80060514b0b4069821645aa02fc2572b71008608e816e803f5cec0b740159c7637ea001c01f002a4f6c00140158006007c1a380150041008e31e92d08043000c00f873b2532246200ac2410006007c39d80d9019601ac0348015004600840bf871522523c24bad86cd0dbe18ec0a482190b0e4e5c39583d100be25a48ce859304920a641d583670e6a225441e89411245017e001801f0e7644a438a86f50d9601bc036805f288505fe29f801f02fe47ec48f417f8006007c894863b0e761c5437a80210482161c395866903710086010891f003e165ca4440218006007c39d8021002a1c540bf86cf04263bb20dcc003003e1cec46788cd25a2234a0bfc003003e1cec38a86cf0006007c39d830d13ce1ca42c382da81bb39bc7334077876a0f7a012c3b500ed007e49d88af08fe04c42e9891f01ba23cc873887310f6206c3c5801f123251ec7bf817f122607e40a488d8803f06e445780dd11e6007c001806b00d20094190839d213e241a190c00301b24ec41d64025927622bc06e88f308fe04c42e9891f21ce21ec41a83211226008400a814d0b0a21cc40d85710a52141c3eb801f00064bd447d90972c5e164c47680252c250c8648f83210b2605248cb88d88373174c48f88af1276037447990e710f61e2c373847f0262) (q (ReplayFast.packedGroup 6 0x16bc0f4856a8283050429b45d786c62b1a2ccc6d10a9218ba2cac06b03891416b6f8536849b131cbcc41538e06071c12681530e0630ec2db424d82a61bfc35686490e061b642db8beb082a289c1268bd50a224b5c67187f9178e154456086790b26465c41882dfad4a2e4a126c6ad0c922fac0a9824d0e0616dc513841511ba148c2b882df158207e417c83412d465a9cb1397970dc200bcbbc936d201e164c63e42df82a6093438185b7082a3042126c6ad0c922fac5d386ad0c9207f651395c11725054e38181c70d5a192446e850502a607f45ea85870e7a339467341fd8d5a19245c986ad0c922f84284850502a6289c46e8ce515820d7c75b81d58cda2ff20a9c6ad0c922f8438185b711ba2e9c513815317aa2e4c64a97af1581054e38186ad0a0a16dc3248ba717c2289c875887310361b8446e8f1f2e9e2b045e384f50b2a2e4c32490eb10e6206cba78bc71e3e2b0443890ed126a24c42d8859906520cbc875887310365d3c78f887d0fda21c487687d70c9218fc1b5880124521ccc3ab81fd03e60ac42cf87770ee2093416f882d0f1e3d3c34a815303aa40ca2ccc6fd0b16237431d836b10021ccc3ab81f10d06164c318917b0bae3cbc46b80b12e9516565f0850905f21bf4185917502620514797852b07a23ecc93d8c8e8a0b1c0c0e387030b6e1bf435686490c9a2374678819317d62f8451385750dca07e42828f5305f20d04b518a552d4e165c9d0836706725fc408e888503a114160fc86e50aea24d44988f1f06c643ac5ea887310f621f4282923b0f3220d43f685930b3216542e0838f131a03ec157818505be5eb492c4cf18d5a19245f58ac117c233c46948bd51a5b0d04b5e4d29871204de2cb813699e31ab432488dd19e232545ea4cf18d5a19245f58a27174e07fc875887b106a21cc40d85712e9e17048aa8bc709b20f447d98ceb972623345b44c3b882a2552356c703038e1c0c2db86ad082a30ec35689558b4652f2356c703038e33ac35689551b7e2d1c6a28a9b2f5e3462677c14300651ab6356809a99db142475b46ad8d5a33ae4aa8c3b0e7a23742bf8ce78dfa0be4b518a552d4e5fc477686d72ef2047c88f96b88d5b2f6c38185b70dca255455d8ba106c628840fb8f1f24762f3c35689bb0af64e3c5e049558e06071c4aa8bf2992b32541f3910292ab30ec46e895519cb084c39e86fd05f20d0452a96a7075a04fc797837b02de0cec12b88a492ab2e844aa8b8e99334e445f84c958a2632648c481471a9925561ad836b12a930ee5f28703038e325461d87030b6e339420a8ce71a8a304660896a699cf339c54d4c1185f2237431d81451e5e3044674c2572cc1339eae08d1899cb325461d81931b7e43ac68c887121da21846a2834124025af409b8da899c723742c792f726d60fbc1f381411bf53266289918925b60fbc64bc3eb07ce46140194c959876237417c809b192a2e841a096a72d7a04c479786e1179e1cc4a248bda8e6315c42cb93a710361cc264aca212b822e3a649c675283525569ac887d0fda41fc353838c8d571aac3568954987f18a47764c3b97ca2aec61d8c9318ba362c61f857501362374b518a552d4e091454d81f926b221ec41a85830c5216ec776859327a5324e55d8c3b1a3215d436c8c9298772aec2ba86d918762e3c649d6a510e64d62648c11d0675323eb0e963e98fb0d9c9d04c6b86f603921c0c597070130fe68c8d4503f6200261ecb2d0af22ce261dc66b17e130e61b1888c9823400ca784c078a36400258dc92f00dd188e3119082963326dc85f4b179c76129257ac6872ee50316370858b04261cf457a84a505aa031426c85da95eb0d9c80b413982ee04e2570c2470065258628885872a6e2482487c57f266923ce1b294e2919f16242ed48cd86ba538a349c14921ca387a063d755212e43bc40081cf09861a4c0fe80c690ff14649ca96131efa154e2ac855308324762415c0b50b2207021aac15905ea0dd41aa9170856f0dd487691f5056e460a3b5c1592d1d0d563e783550e9d0ade2c982b681b7036c5dd4763a30e1d8c3ea43558b261f5c15bc2b706a90666132978e81b716dc5b880db170a066425347638b260ada2e9c73f220d129e1ba9195297e21cc2c987d724120ade0c2898c83330adc0cc84a706be2c6c58b949b1199129e25382b7119e066406d878d148e465443d883510e646ec57a8cef19d61c7c9be85d319d2465c2c9872f2696117c9f48cec8ba704c4373873d0ba6339c9f881f12665174ebef83d129ca33b2253c8cf0332465443890ed19de1b9c64744a58e7a484215bd6b501b5066606d8c6b25a20d7460389610b1e052423883d1192a174c38f919510e620f42fd82411885036ebd1819901b635946b58c9b19e2355c3768375094a1f7c15b44a5913a4a7215bc3750dda48240c282b70ae2357c8188d591ad214249c885e12b56225215bc67310d643b494e40db8b6e0adc0cc84a50dc24654439887121da129c06d8c911aaa0dd493f40dba32a21cc06d876316362464446476386ea465443890ed10e61b843399391111a2c62253cd511ac62c5c8c5888c81b7326406d8ae0894b33ac6728cef15ea19cc2bc9636856f16dc15b431b86ea0bd437090ef21ce522c439887110fa425c0e787d70f9a1fb426195fd063648a407b887e856f1d8c2c281992f46) (ReplayFast.packedGroup 6 0x5d4c689536d997615c4657534d9cca4cce7999243268d4ad60bc8f72a477106431c52019b3e15d459751f784820c24a7b85faa34b1a1c96651979c7a4002877c6d50a1b56542e1424f85ea56ac286824ea1ab32a42b88cb69d6f00bc20c91f68b870bec34a85c313dd31261b592fe945f309c60a8c492f8628ba746c37526b5352e343885d112a570c3594aed95da15e46564cd983f2506a622d5071a9615ec6c04b0f87de0f9c34a892f1c3d295e29a853d0a2a1a52295c52b195d278e507835d14251d4e55a836516b91d0e75b8aad06ca2d52352d2792e15087e35290d480e301c495a8071043d142e59383651889026e04d8afb06c63362038c703038e1d0c513807117c25d545c940718e8601c474686fb082a054c5c9835f0a162b023a1c64914421d0c5ed9755171d1d0e32480711d1a2e3c37d84150c92054c1af8abb0a171d4c908409b86b60d7c5864071813601c410fc64902a62de204dc09b043e01c43248e8d0a1605244f18be50ae62c3c5e0450b8136278c28580708bcf1a1ca6b450b8c922f942ba8aba8137087c03881530e06026c1788e8d0c92142a04dc0710db23a3410f936d101621cc2c3864902a6026c91d90eb17b5142e9c792d0863f2a64aa58a56849f1f340ac9171063e089415c824f0f5e1d0c2f3850b0e95087e10f80710c92278c5e786490ae22f9210fc071043e278a73fca7f0af228126dcc68721dd087e3248e8d179e2fc42bc857715762f0427a868721de087c5d049e38dce01c4324971117e114ae6d88c4d2ea6341a0eacdb90ae635ea038c1d500e2163c74688dd029214ac6c58c5d0d270fac238452b9d1a0754038852b0b1e05249b58be117d651d45878bc68a5701c40ea81530e060bc62c781490d26310c738873d042659947a9872b2e7246920c0c9eb01fb4d0c4f1407183aa3a340a988dd0c761c0c5ea81c7256a1b9c0388beb0ae2439c0c089170cd2317405a934d0a0e14245f086fb082a56946f586d720023cbc123831080e3075438181c71d1a237431d807117c210540c084f52a7a52cc07e8105263e4cac79794ba83034ad43738d8b1cfe2f1a038ca27256a3a340ea90e710f61e2c438882510e6206c3738703038e054c31d850902b215142a3859307fe37ac17884f51e320d2418681310a5601c40c042f19b165c8c5e34297852e0bc2495c031078e24aa0eaca2715824ccc0ea8bfd0e06071c74681530db2161c91d8be121d621ccb8b938f178d075695a86e71d1a2fac2ba90e7122e21ec6c581d5106a4b5c9009196a6db4e3c6c5536182e25b2428b8e1ea67f440c9c78513298e41fc1f3846aa6671b845608bd50af2245c0ea8bf2a65f557c5ae531391ba18ec6f5841113dd4c46af586d6a61f2d7431b8b9aa5b714642d18d88a5434a84597857716494a862bc857b1ae13d3e7a792a0859f0b3c90252d1957615ec5e052b582a62dfa6d0c1f90b812cfe59f8b310aea368259fc5710af22cfa950cd730af62cc2617c6952bfd30b636a86cf0f2a318260ec3ef00ae14f2053c247014e0a9a60dcc2f06c20d6c60e4afd983630b256acafd15aa0d7c60e4afd86ca0d7457e529d95560d945a949bf806200bc00e8249137d49fe28c93950aca4c8ca5b8558a4b30524710830d24870fbc1f389eea4771bec20a85111f924daa908c5ad0a3245eca8151f78a3657428ecc6d52df5327e1858313028a27ba602c06b13de0c32601cc0506c20d6c6014c0598d20d746024ae395c615d42bd8c9e99032b7c2bc8c809e634c445df85751565397e72f94d91a853676185830d2ef247da6a7c2fb1e612b9eaa0892a95c72b8c2b98ae69a97541c59e4ae59a9632742bd8ae49a9715e42bb8ae2987b353c2bc8d4a965b2cb461e8d9c9e3f3c7cb9a8bcca3172af42bd8bc287fb168c4b043d587aa0ff2872d517083a038c12d50978e06036a83fcc3b26f940c61b289ba9fb719fc96f4aef994a15ec5774e4596fe2e4c513975517c138e62bd89ba89d316a44b04433886613a471c84351c89337e37087329843337c1ad83611841337e619835d19bd3ece560836516d13d4eada924f2cc93d3e2bc8577164d3c7e2bc857115713c4e2bf97369d6f0d7c1ae8aa89d1b1c0c2db4c1b86b60d8460d4dbf84ca07226b5c49907e535a646b86309acb37f42ec4121824205326b1c05300ae07126b0c36106b62d526aec92f0a69356e98b94b712a935566aa8da10ae635ca6aac5712a8d354e91185db09f2437a6a8c5932dc1353e5de857b1569352e2bb8ab29a930c2429c4d4586c20d745c1410b82160baa694cbe70ae22f424f0cbeb0ae22f52327c0cf01c61402323c6470e062782323c64f0c8d33c698f97a899df1444789482d905a15c42b98bbc905b20b45e64ce7878a0552547ca0703ee07ec5474cdb83ce4a8210ec0d101c20872616cc2d06ba3362617cc2f06ba336a672c3632fb5338e8b39602958f19e47ed45d7958e175c1af8365181d3256018801d0491087e10f8f18899f26342678c3a991f3ebc19a45ad8a3216b263ec2f906825a8c58583369877144c2c08c11ae6e221608f856a8ee31dc419d482d8ae215dc5df4801819a55a20b2c6fd066e0ce412c816528a11fe628986d688bb0fbc22e804b0a791e3e16497a08eef0164188477185f20cac921816e8bd31b442f486ad8a6e1a560a58cee8c7f)))) (q (q (ReplayFast.packedGroup 6 0x465443991bb107a1c0c1a48b790cda17848d780ed04820f44aff9605185204c45ba97eb16e50c7e4f7830a83e707cc1c8424f82b22d7a0c4d777288e57fa063d3b300d322ec03488ae8027004c06380710dce1c1443890ed063e2e846dc8d3b168d004e06380710dce1c14439883d0e060d2433685bf048206240098a15148a0f7c2b7824f10d20dcc57e424f950a30e45054013831201c4373870510e620f42df82410cda031c1b487030692093c00983b92e2215bc373870510fa1fb44398c3d06e6234c0fb8c39261d234e5568dbf1551004e373870510e620f42df82410cda2c041ef88d30025093e0c480710dce1c14439866d018e093a1b9c70306e657fa1dcc7030bae5044aff858906e735b496c424f955e2e0c4de8b9a831301c4373866d018e0da42d88523049e28541b98a452e221b9c382887d0fda21cc3eb89f314264fe40c443738dce1c1443e87ed10e61f5c505836327f2293c0c483de849f0da403883b91b721b9c3828873107a03b41e897df0dce1c14439883d01da16fc02391bb2686178443886d912022e745c18373049d0ee603880c7174e2b049408b92818f01c4373870510e243b41dc831f1bc636e41dc8de306d216c403886e70e0a21cc8dd818113be031c68c43b99bc601c4373870510e646ec41e8703069216fc1209605077221a456e8afc90d31b9c50d88ed14310ee60388de30dce1c14439883d0b7e090438183492c0a0c2c1798db90cda1b9c38288732376004c48b8c2115ba28ba009c6e70e0a21cc41e80ed0db2178443483b90b7e011c8dd934310e21f343a58d072f86004a6f1cba100e21b9c3828873107a16fc12087030692581418582f30e0a21cc41e80ed07a216fc12085e10cda46ec43891b117362e0c614874b1bc50ece283939686d31c0c1a4836904365cc47ec436980e21b9c3828873107a1c0c1a48e2106d22a441d98f0a863f0c7c54d4f0b943e286c7b58d3986b6284a1d9d605048216fc51043698e0601c41d98368945f0d6c69c88ed19f50ece1a4858f2c0a052467797770f4619747198f4b02f23c2a1b4ce210e0601c4373870510e646ec41e88710692439c62e83691ac217842df80ed26860f7c12080470ade56bc7fd82f3193e28bc3a583b30a7e004c5c450e78dce439c5f281ff2c0e2e3a873c70510e646ec3368add105a245c1ad8b8911da2e1a710c70300e21b9c1a4870510e646ec41e8ba1173e16fc1209605173646c45c1857115ba378e4668b5695fb284c6df8a0e94630d8caba436980e21b9c38288730fae2bf45188369171d300eb0281491bc63882517d0e710e21f3443987d70dce19b460183df0e9628bc0a88b88a4b315d4b1b51b1973623b45cc515984ca1a3c9c64b2b8cd61a1c6f492ff165656443584d179ae215cc6cf4c25a6ba2d12609cd1711da33e246cc8d91a2d099e36791d883930d6c1b08c12823730941ae8cd08027439c43887cd10e61f5c37386d905ea58cc0e482672b565b2c08d801286d336fc1b4945b18a528c6518815114952b763368adca29305643dc50ffa5c625a256ed0ff0bc25394432c24107a230a20f2c17327725b240f247b99ee610260b996c9099a077c7928e5502fa3fd21b9c70510f221242f286850c1a01943a8927d10ca03ec92c866b081221c43e690ff0f7246c41b9935a8d230d8c1ad8adc8813179434884090c1534ee1b1947e961b2c34a5191491a75170e36a85c28b331bec2cc483386b64562170c0ef05c1030e32688328017030c00552598cd64d02102c0f9040933be732925889d333bc274405f8bd6017a863c673218d310e2c78c42a693160cb1052e7821a4b9a8c2c02f23090c1e04683069ed31b647b45227854e489c15244618ce6118225dc03709754a061ad93489ed715c438348ff85f2589a1a2c34511fd34fe335938a8183006cbca400b8182002a4a5c5831295069607981a4800f0aec0034205839e0812669c6732d65330633694e0890319f42404c71ad921e8a634d7cf0ce619ac6604c29915e5734abd4b39941219b458694a3229234fa586cb0d140a07fc59c4c1fad9259ec0b84aff983e0d941ae8afe983f307c1af8ad694570d841ad8a2a984f30a4613835d19a530a61b0835b18292916522836306b627e246cc35b0e421c7c0388d1127c62934444937b03fe236467c4c1798d20d7c56f4a4593f60d7c5224c0398e21c1443887cd10e6300c2eb87210db2539487f85e107a209047998c1718520d74669928119a930a636c8a2f18523dac6074c178bae31c4a7283d121fe090479985e10e0a21c43e6887318061c8436c836106b628bc60b92818a125a1c9404c31a83230c41ae8cdca8330d841ad8c1e98e31b94373952506b631c2a08cb0711da2be29f1cd0506b634da583d3e319a20d7c58353ffa7fe33741af8b109a73341c1ad8d38a7ff0d8c1ad8afea7c70d8c1ad8af6a6bb01c459288ed165d35b633f80b300b20a9c25682d526b932760fb94ca94e30f641eb8c9d14e205646b6523b8df61b4c91d89ee8a1b1b54182850ca7c342e482d86a92181133e61d846b01c24e4c26743fba3aa01641fd53d5a32a11fc43c53d187b20f5c53853c9899613fa9e1c6fb082a4ede28895d0a7632c3c9cb539b8a222484b41814320010176058805ca6f359e4710474b8db21784a7285250e95344e62b8dd51976) (ReplayFast.packedGroup 6 0x28fc9f84a6b87c24f6c32e47f180e22ffa1f0c4cd2a9e09041f082eb0fe23954535908906122a2651f8f2494d72a945518a6b15062a6437091c087c30bac8c6834107c1133632e83470e76305a1f0c7f121110e6eac983f8850315e414042eb85d64a241cd89f9288e5ddc0419649113e02141a083111a9e006406780cd020a041c08484cd05e609dc0c88157053e3a545678acd158a2b6456589f50dca14246b781591e2e0f8253fd0bf1caa058421b8e0921a529c61de82ec947f05e43dc43ad8cbe436a175ca7f1b460e6c17596a3212e0eb41f990fb0b12126464343ad9b460e6c0388a7f05d65a8c84b8e55217e058421b913121a63824962892b005e3c4a175ca7f0e7a0bac02d83f307f243f4ac942eb873601c46d190bf14fe1cf472a8a3f212e0bac0b084371ee6434c9628031005e00740a682491e4a43f40bc8a71075a386251fc341147d29fe1cd80711b46395466e96a3212e1b845448a7e965b00bc00e814c95131c14439881b07a253945968d8106223c9417e81711ee6365c0bc91551511360609896c90a5e365c7b94cf1886e4b148694cdd8736368c0388cdd14aa016c53f909699bb0e6c6d18071147e0d0484b8a7f07f24d241f94a7f9caa42fc0b0843721a613ec6788d8119ba436251fcda31b760e6a1d6ca3f14fe0eb45444dbb80e242226dcd027085a40a26d1d6e9073535b60678d6c9b03350cbfa91a90a0535b606f821881e71d0c383400581e60ab416e87c90eba1ec4002477185f21bf419b837b05f21bf43b849e9a60644e4bcc4433886627a26a3c05900b60c4a0d1c73d0742068c68bc4c90ba9321e9b782ed09a65d1a59ec34106a12b9e36886cd15cd2c76269936e954f145429a4a8b990e2a2c21d84351c552a2e719843720ed216e343885a86e70fa41b949e786820d444f349f9a88e5ddc18949c7a88e5ddcb24897f86221b5429c421f843e436c83286a921a522ae0b082ed09f6126496f44098d2a0c321cdc39b11562eec1cd88ab13f22a9c1a0840885d71cf40b996c72db2037c06680e1041a0ebc2ec974105d510264e3865d163a2a2c204897e954f27e41cd88ab154d2cce5c0815917c52a2e4e3897f1ee62ccc0ac8a8a96672bc41cf8cc487c339d47ad8f6307c23db2545cb37073e37024bfca0d15162a742bc897e963b2a1c6cd914919612a9e4e395ce9497345c83a49f987363004455c347115644a21d6c5090dba19ac37983ad1cfe2814b848a4a91570d1c39e8c16873f15e409a839e875b1b7433585e107b2562c8df857905ea27e21cfc3d9298640b21cdc39b068e30045eb8be317da28a4561866b073d0e6e553866b167a0e6c6ac8b1d1aae357c537839f8d0e33b409a904887372a9c59e866b073641b41cf83ad07521c9c343908b24920b1492a92030af90e7e8a197652812420c86e84e3152a2d046d18dbb19da0d94843858318b24c7c924867f11550e6e5998fd907360e7c6a34b3386ce2ccc343908b19e247fc26a908320f2138c2148da31ada1bac9c895ef1129351e1d8914323fe351c3114aa7967a37645538b511b9236d4588cb111eb135b65458dbb03f22cda6a3d7ed28120ec26a1c0e323e534ee049809902a93376269934908392a7e5d28a9f19b9331e0868500993b0c2c186805722412a7e5ff83470e764a648b28c9d231a307c34b8f4721161a2454f8cc702b2370a301d07d2036180c8464d179c5e10b483c4cdd974a30245ff4c9d95461cec1a3918d2532307c66595bb1b89322e8a19408990f4214716843920e5320636e886710820f642f986c32701305e38a86f50cad30261a38b3d8e761c5437a865722510b0e1d882c307592c4640d88312a152c062c396c50a224dac37b92f708823f2257ec63d0bbe5faa3f0c7e10e092b7641e91bb01da554c9f44a45a77e235c6464805917622bc15f8958897b4cdc9c683b7097a2012434c5a3262e14644344a2f981215c460549dfa40215c42bc8b3c937b345c2bb85711b01257e04b80932845240641e881b0be61b0c29648f7812e024c15248d9a5ae5e74bef48658bc2539443285be91a715fc2d1927e90d352dca1b4691819e09da253c57319e50db6b3b93652279056e1b6815b06390f7e1228eb08773091481243b39ce22c3c122896286e7170c186407387a20eca009c01316fa004c512801300e60dcc03886e70e0a21f43f68c9d157d0dce039801316224ffc66e83731a6e15e46a194011a8d0dce03884a680e7004c1b98073283201c4373870510fa1fb45b38bfd17220b64b35407380260dcc1dc807286372fc43398bfc80e701c4373870510e243b45fe807306362e421dcc01306e601c4373870510e620f438183490e3e0f7c1dc8bf100262f4c05a867f06b61c8438f887b106a21cc038937b28720f4484b822111b10ee63818349002601c4373870510e620f438f83df17e201c400986e70e0a0ee443943df80e20da45f843b997a6536c5e2437380262e921b4d3792c09004e1b4801300e20dcc0098b6e86e72dfc5a982d91bd10da60388373232a21cc1b480130e060d243488c690772465443986d911ee2de455585e1235e5c5c1208b7306164d242e143b996ea30e4555437386d2004c381834900e21b644af8adf191646543358873107a0dcc1858c172c6e5c5c63f93490b8632021b9c2410b7e321a1b4c0710026)) (q (ReplayFast.packedGroup 6 0x474c24c80db05da16ac20f424f868e0d041278c8b0cba0a02127c347049e0d041d7923f0cba16dc06d90bf1fea39547b9817b159d093e03c803b0a221f4a10fc21f09ba138c5e3421f97d6137c5df4079868e0d0403c83f3190e036a061c3f307120e5cbfb89b71f6101e69be824f00f2450c44596ed06824a5c1cb83470712087c6a79153133a26dc71f8ecb22a242e48488f5b20b6409c030808b0572075c18b96a116e22dcc5bb8b8101862de210fc24f00f2450c445814b285200ec1828b3d068e0d048e98659043e0d1c1a08281886a036a127c305167a0d1c1a0803b0e4e13ec12791530cba06e621a81b8849f1444a14814b0a6a400410fc65b17be0fda0d2cfe71c8205ec7ae4079875e48fc1a0838900f2353c8a9899d034a014405e8279136e03c67ad8e3f204e416c0788fe4834b454c91f8389136e045e7ad8e3f204e416c7f2915101e3402c156817b034901e61d7834100f246acbc14079829650a401d8511075e48fc1828b3d068e0e24800865b0d2e13ec9fd8079043e191c60040799caa3dcc7fa8edf1f8205ec7ff403b807601e4a2380852512083ca37403b981200ea01ecf6d279e383201dc079007a29ac078824f0076016c1fc802b005e0f0408b8eed299d045e0788c1f022e0a047844117807a00ec02d807914d603c412783f9077e0ef41e0906b0cba045c5374281807600f403c8a6b01e2093c60f805b07f20efc1e0975b03624cc2127ce6502920dca078c03b14d600f403c830901e2084c39e93b31ea503c601d8309167a0d0403c8a6b0cba00f409e805b0b6e0e6c54480f114dd04f62c893b3074a447a078ce551e4a00e4544805b0b22064c1c4852307d214dc09e8d4d0d9a1b4428b877d045a545c0b887a52b8a3dcc07888ab074a3fd201dc03d0076351c03c8c430cba0304189813f1c620c2c36a96a320d60fe406d83bd022f0bb4bfa96572bd900ee03c8c43007a1974b518a6b0b6e045c10995b700761d649d9924e822f01e4621865d2d4629ac2db803b1512036c5108a291436287c50e8509022d00ee72a901300760e24b6482811fea0e840db88bb049d29ae01e807914c30bac1f992e9257e052462191fb0a6d279e713905f086241724e3c59717611dc6bcc89e901c609cc11f403d8cba00f421a89e701b500f603c952b007a1cf432e87250e4e1dc40b084d9138e279e1a090f6938f425c5378d591abe326c6ab85090ae2165c8b1477189f644c426384ab0156140a0dcd097037100f603c952b0712271c8838771042641acadb8341093a19742db96651caa42fc7fa803d05011dc632e89e7086a036c3b896a293cf279c3b8c65d00f2271c2c8911f0b6e325453080db19ba0d04585877093cf5fd44e38079220e127432e8591223e5a8c06d817302c2131cbf685b7049d271e03c952b0cba16dc58c41b989f606e221aca6b138e10d421b8e54938f393c21c90d285d7163c2c883f280f30bac4e38078933b28fc6b6825a8e03385c70744cda9f618e2257cb33145101e638082eb1b2e0d0403c802d02e200c41a384af061208cc116865d0b6e133495f858d0a6e1b34a8b95c505da126487d89c925ea322c3dcd0ab2eb258e2266cd97068e01e42db865d00622982257c2eb1b2e0d0403c802d02e200c400d834713ce2c7429984cd095e58b495f85b709324bd4153824f9dbe41948098f73050e093a257c4cd05d6365c03c80310036279c58e85330a620d04016817105f60d1c17691312b8a54543dc841d095e18b42db90131caa3dcc86790db1fea26748174a61a17e05846788e5480f301e4380494f94da29842708a668e03365c1a3834101b501e61758d97129e229c59e807900b60c244978e1f0a6e1c9c2c6925d115501e61758d97129e229c59e94291b7201e4ae282ed0e021a540198e1f1b770fc427d470185d6365c4a788a700f257141768341167a36e41a383e909f6387c182870123a901e61758d97114e0d0403c801d02960c4436786d321ca37aa03cc2eb1b2e2cf4a14894f114e0d1c2db834100660ef41f48deb05da0c44b1684fb0a66068c99a8079046a357614f868080f30bb427d873d0c66132cbd58edf223a01e47fa494f9b2e0d1c1a080db1b2e0bac59e894f1b721f4c6cb82eb167a253c6ae8db98daa145434a83109abb365c1a382eb272e321e27d8da29527052c6ae494f9b2e0bac184894e94e7321c54984df14e5368e32e85b714d6395421b90d29b2f3024a6788c92265360627d82ec9adf35b41d44cdd8d2e5a7c86d440993de1022643c4dd09c629ea5efc3bd15492c7688182ea91931cec4644a6fa12e29ba567ca1b07b22882140c1312d923dcc0bd9237143a286c1408a2895132a2472a4a05943a286c9ce8a1e93ff0b2c13849f79416281450689f713fe1b9c8e04aa585da036a551cab1026a2eb2127cb53049e283a54fcff51caa05ec7b94a6ba17e42e421d8e3e873f0e7c5074a3fa4364f1c1d7412180b204824dfc30500b226fc1fc47f180b20fe21cfcb6316ce2aa41cf8b5c8f73107458e91428d37388c813843720550f866dc8e2285d71ee417583e1071227e4a239777113e02141a083470622353c6f580cf01a2041c54f87f104ee036c12f869b20ca404c82693e51dd640ba3dcc3e1114e27e21f0c2eb07120f849ed96a30fe229ac72a8a9f144a2df45ef87b902f6) (q (ReplayFast.packedGroup 6 0x11be39c871488c7428c821865f215910e68488e37087242aa218d0a51c6e10c484c4195832a38da1f4ca8f14b10f3e71b842d21310f063448dd0875b314462c8c0d0de65f121d0cc8f0751080637482008733237486c4395aa66159a1b9c727074e0702140ce331fba05ec7a5421588c60f3a007d447062100166cb80052eee511c04280cf2512041c18886d50d9e003c0cbc959053d003e1a08347000a19742db8085019a041c08280830036033c1388b13000a02140669777288e0c449448107020a51bc98e8399001d04f698185568077327c122824718090016002803b027a065a101c2f91b39072e743940f1605065e0029132827b1cec94c40f189f626dc10f90b881b710646f540ab82864eda01bc3052141001601b8005015600ec39e82130b2203c2055c037000a16441a383410cba02ac1d083a325ea442406d92672fda10d425087590292051453883f8815702ac1a38037000a16dc32e8341007646048328e55032e04f41cf83892026030412182752099065e32e85b71caa46040c9814506120c1485083f92026030437d83bd01b6097c176902f093612ec76f40ab868e00dc00285b70cba0d041c48e5520ca02ac184819701b610d40b0849d098e50243ac419786123c942c88193220e27241d290ab00223fd2055c65d0b6e39540c990130486036c826843502c208d4263902f0a0612ec0558ede806f00dc1d08005032e0bac1f992f5029211ba0cbc005006e065c1d083a30b1606862ed85d5021e067e26484fe832f00ec0028f49068e0852061cf2500db4ad472a4037800a0d1c1a0803b230200dcadb88a7033d00de002834109f6084c2c5873d094a17540f784c92dc9001600280c3032e0dcc0e588a7072a0e8c1d08347068201b413c867f05ca447c2db849f2e7e434c7fa90ab1caa3b7c81790cf1d2207340308037057211ca036c197018600ec036830900b652641cd406d800a030c0cb81cb114e2cf41a3834100760a04188806d05f6080a036c197167a0c4417e803b06821b5436795d11c7a01541a380c3000a072c453839507420e240d096b71efa16dc03641a18076065c18882fd06821b5436795d1077a00140d088a709a658ec91e8c6086e712442474281860a01644df942907d2474c933837283971264bdf41a3a19e0eb48264197914e0d1c1a08281000a229c0618197098e0e8c01d81a30e56122c98b97ec8347131c002810f2805065e1a38341032d068616087948187229c1a383410076068c18481a107e6016c288892109f6030a0d1c8a7000a0d1c1a0803b03460c4436791d903964df41f9406d80da3f047fa886d1e49072e06d90110869068e4538005167a0d1c1a081a107e64afc2998695077a2a940d184fa8343229c1a383410502229c00283470682043c9f6819782c2036a036ce131c6e393c7008e251c363854748819700d906568528437212101e637d914b1f9100161a38005074a229c0d0807906120c0c1a0803b2932036c0ca90fb21fa072c21a839f80b60e6a0e5c48b262d06568a18c8b086a0bb402d92d3077a4502095c1cb1df500161a380050b6e229c0d0807906120c0c1208b3d068200eca4c80db1caa3c947fa817d13ee06540ce8fc11dbe3df402987b90f6a08b476c8191022e04ac30441cb82fa05ec7734005868201e48d388a703420c241a3803b071252640e58019005e5de41fc82790b6e036c72a90651e4a40bc7fa843502c205f497c85fd0009072e1a3803b00f20c241a091a7114e14fc8dc8e050b6e39548328f25205e3fd47b987c503960e7a007d0651f8241348558f25001e3b7a1cfc7812c85093e97c816083430684469803a83430d1c0d08215914e0d0427d819e83730c249b841a1add601e20cfc3f30371045e4e88c07006503a63a28e5d1e21030e06d853924ba0bb205ec41b01d101e603c83470cba16dc39e80bd21fa43ec1a0803b018624846a780db033e128424e8434818701e41a3865d0b6e1cf405e90fd068200ec0618d4f022e46b40cfc0db04ea3a5c1cf41178b121cf4078c5a30ba9030e18290fb0e7a2cf41a38341007650a44b096832fbe474c2d383e909320dca05ec3470cba01e41a0803b017a248418883f305fa036c0618215251e045a061c9210e7a030c1d740bd868e197403c873d068200ec0788d4f07e602f410a929701b6045e21a911d2f1213fa05ec3f307120ebc51f923f136e02f2078c0790e7a0d041fe803a81d30b4c07240bd822e03c40288279017901e603c8b3d068e0d0412783110a1a036c0748399074a19742db90ab1fea3c9472a9065002205f40d0819f144228a450d8a270ce65192074c3410076093c18886cf068e01e459e91d905f611b41c4899d078238f402a865d0b6e3b7c72a9065202640bc074828710ae0ab48ef43c1868e093c188834101b60e2432e85b7086a3c9472a8c8b2fea3fd498e886d1f81093e1a383410712093c1cc83a50cba16dc1e08e5520ca404c12180db209a08d43dc87b3023a5fd40a680591b450f061a3824f074a0e641828079167a0d0401d85112852052c8e983c107d216dc32e80db09ba0bb420f80e301c209840b687b889bb121c4a543c18076144412787270a690c4e336866b17e5093e1278059062605341cbc02f07f10dce20f8aa4862701e412783e9285200ec02c8347060a2cf41a0865d25be) (ReplayFast.packedGroup 6 0x13847958af52a32164c2cb8ddb10fe36f23a4ccb71b9643246e642899b160a245c7448597821c0c6c5848505e21d245c789a115d243245a24749968e268468c44859b1612140628b29198512166c5919510e6206c242874915d22d1c8648afa8e9326845c744859b4e2d144698a988513268455d40f3ad4601c40028a9d01e5072e53a8b232a1635e2079c0f3051220b437081cb15120d743a4428981e620b45b181cb06ba2e3a079c7031e4e0a2417880f285132c845388a890ea60a240628bc685131d4c8ca8873107a2c842428289190617ea242c57718cd0a263a9919510e6200c59081cb05121214641c3db18cf03145ea4485890a1364adb4753a32a21cc3708c3d039623cc3a988ed15652a265ad829916b929c65b18b211e4e2a246338a711653405c1ba8b2898cf3c9c5908a892c6e0d74594c0c51a312c561ed85fa953b3c9c9998a898e0603ca543cab32f6a2d6a53ec0d1263e43a20f6cfaf03da175252fcd170bb529466228b252d4a33e2521c4071d9d12be02884ae941b038c8cf49f784ae0cfa45ed07f26fa440c1df84ce85ff0bfc9d5474388961742348c107054d120e2bd84828aaf07a407244af8d22191a240d32324564e4a1d6cb7516ba2e24ba98bd285e75cc421b40f381e6004c3a182f3164226ea179c0050e3a15bc61e92d125ee0f4458a875b2315072e37091950e0e21cc24094e32fcd03ce07984af075a072c7b48c471652220c41088bd05e6072c7b48c471652220c41087230eaa56b452f8c8306ea0c744fb8a7d2e9e155a45ecb031a1234347ac8a50903b15fc2b344af81e60eb417d86d5095e00149d88c470396207436d8a9d198a37041aa8d1a903b53bc4358883106a207415b8a0d196a290ca858cbc903b2c0c5288d0d2a163452257c0f3075a0bf463d837f02e20d24257448196c619f45e040f381e60eb400980050daa0bec9d886e11b410eb61d68481188e3da459481cb1052207445e4a5f950e366c7468cb0917b2b0c5f18bd71eb228a2240c0f3075b0c4445e8b95188e072c544845f1b3230eca778a0d199a12041ba8c67075928365068a5f15e1120666682b7101221ac36d8dcf1b1a12046f24ccd999a329c6628a43197a1b6c66c4d9986fe0d241748d98917b0c4445e86df2b5e30ec6d0cb210e863cc448b4c3b8e7a30ea6ccc07d18f6413a6cbc3491b070dfc926906c895f12bc7a240f396421b840388c3d01e50f2e09f82f9048a01ac75883cb2af535ce0669560989b315c2b88c4c9adb2d842b88b5c91e34754670431b812623c2189c3130635355e04b8d5691e33a544784d5791ba024c6ab46918d225e0a6afc0970126032406a97d49ab3222ca234d579d2e23c26a3c0e108d535068fc9277054509ae8f5826a813b2b0c5e4809d16d5343e51384e1143133fe1b194cc99e30f9488d4ce184624c1a66ecd9902b232ba66ace65029211c41f783e70e8f0ee4019429780a60a5a099c1330e8d1f561ad87d48e932e245c68749170d334637382f51ef532a66c886791bb9327e2708da0993750cc88189bf26f9130636984c0991f09c49a28d4e991719dc3398b62990f0994a124c85955215d45b04c83996a2bc47ac8a42953336f47ac8a98990317842f28bee982701c46098d0498ff097c76c91c498e724cc2ed4c6f8cf235ca2e5c3db0b9531b633c8673194910269fa830b048a1022630c1fb0fa930ee34094a098233f1c79c817b1c39222e911888b224530360a591d290ff1bec2c29211082a21fa604c64b19012c56a1493c294e729cc58a835f19c1301e858866d239d2f7eac2882891d35764bdd48c18db64a4a45ec4cf188230ea456c8bd115a23a44604b339c12058258ec17d02f23f946ff8f5a94e70d8c1ad8b0293cf00cc801811d0aa9253e539894e800f419c713905d13ce4054759800685670ad4159902096373bfc77e4b19af56038446f4b1380a20532567c14b16361a52549d46b2cc6159a45ac143029600cc8ea8a9284975aa412588b4954b177c3064a9589b22b72544c5130b0205246084a71995215dc6504a6f8ae2343a535c57719fd06a60fb81a894bf0d5459b4a5998e6321226ec1ff019512ee25d8a5903fe2d0225fc4bf1c0d10be26e8c3509ba10ba52cca5f09762c5251fc35b10161c8c3f287df299127de68d8a9d198a4d6c6e0438b816a0f9403340e98d9e10548ec401581d200540bc838a937f0f9c34a499d89a617624b0d2c502c111ce2398a0c8e0314dc9b586cd2b3504ae09587011c0d1e060be8f0e886f3f947f684371c291d163c08744924f298c4938a6891572cb43f848a783be04a2445c4f90bb521b633182170bb5215e0a5848e879f0f3c848419f833e17523e9c7d306ea0dbc66847d398da0dac63f47c5843a50223dace730c52159a3d2c43b211d0a0e81f900505063af23c0c35d06c233823bec0e329211d16611835b18690f0630085711b064eb41e04601a74a4eba2ffc6010bfe407a24dc49b0e8a37920e4cec7214e11ec849411b8392046a258cc8306ea492c66a442f86c62b6a215c4b1085642e421790b28e8b19cc33c8d948c8f5c4c15046098ca6377c72445a7abf20dac1b78c6e8aaf34346e38c5089d742ac82b9021214a13ac84c44dd86ca0d8458a44bb83f207dc6a0449f8ce6568a24dc6750ce63632247c92f276111ce54a81fb14bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ce00b802b07f259c22f4c5771a6915f636a8e0a87db325c72943ad8bee17ec2ef867319510e9e1fc87f12b0d0c9605d8012855f164405892e0852f164405883ec817701c402382af018a02ec14b82c38e7a162c4e2906a852f0abc06280bb048e091402382971cca163c0a491ca852f0abc0628241232a21cc41e85bf0af902ee15780c5008e0c942c582131ac61cf416183092cca02ec14b85e8864b011c1578b21018a09048d791950bc221cc41e85fb07a254ac2be42af808e0eb400282af064a44241d283a711764d541228247012e301426dc3e5081f119cabd4325816a164400293b3038202547be84db00760f94207957b0ac21562157c005016a19fc13c8591084e0e240c985f3243e0c9439583a525f65a5475d8e2f20a20abc83646938b2239940a48692864b02d413c81932766136cb648e2f1d765d6c19245f38cfe1644844872b09b60e949d943ad808e00141d6852b8e7a084c77943ad808e5ad48ca88730fae0eb42958d130ae233aa1d6cc5d232a21cc3eb846d000a109c1c483ad10e61de42f988cd1d162e422f9c5710be62fa23bcc87121da21e43a88b6711de23ac59546e78d0e4e4442d8a95112917a68d595208b873df42aa450b88ca0552157c2af110104b6924812d24aa269a26dc67f0b224bd418488ba897b1c941d744b58212464a247c0e513aa54d2230d23f118606fa16fc44b0a69011e0238012856f42743039022808f01c424784610dc20adca7282df232a21cc41e85bf008e09048dd867f07a21634b388523000a109c2369349097a170c131830b25ea0a8216fc48f08c20adc8ca88790cfe11fc25a919510e619b436d890f167e0b7a25ac48f08c20adc8ca88790cfe11fc56042b7891e118455f928b096a00148ca887b106a21c426d92d7056e3444526950b1a150ade1af82b689b7277c8ca8873172255e45fe44b5a51612d41af8c78896b32e4634925888c3123c2368c5d09b60014213850b0bd22da4465919510f21d4434386b1096a1b8443890ed2722076caaa82af01f621cc8dd934329ca1b6c2f984610aea201cb5289450ef117ce37094e5232a21e43a8887323761a1c46595550d62118407d84b50fde4a7a2f4cb670a17001426d8c5d232a21cc41e848f06ca22342f485e10b7e142c9c78bd48bd3136c8ca887311e631741b2888d0db65c3c0028871091e17a42f98d9f056e32e22f9c56f000a1cf427a85f306ea52fc2c9936e8be74cfc57645e9a71e3412285c6e10d0e09ea26dd19510e61f5c55684db157e5d4c55544db95ae2b148648ad8891f136c4ba809b0482142c38f84db091e1b6c3709195220221cc2f08a508a17026c120848f1b1652ac04d824124ae311226dc0710136090433c848f0dc2465426d887b0bc220d46228abf134234445268c9f1a3d123e24789750026001404d850b048a326c247809b0482362c37091010d8617846b88b250bd229e2285cc3b091e1b648ca88750be61c84543850a8be7026c1208b21187a52aa247c01300e2123c37380050cf2026c12084db0e0a1784439883d0bf60f441ed85f329562bfc1228c9b165e0d7c68245f39dca4a82247c0050cf2026c12085f329564a7412282470cf21b848ca84db10e6178441e896f0bf6123c1ed8cac8be7026c1208aef15ca440c37091e2813723b406285f3013523b62f992d1018a004c0a98d8b2c6d04e609c831c8eb71a0cb5f45f38eb617cc0628b068eb722f43ad44af895e489a3adc5f3124e054c062829915f11b9637288ec8a5b0f6c29645f38be62acc49385f3018a054c5cc8b8728b207dc50c45f38be63cc44bd45f393ca25ec4938153232a21cc41e82f90cf229243ad85f30bba1fe437e918a94930f4477249e593ca249a4bdc97b124d279661e897b8cf2054cb1b49758c922f1a493c0c50025234e2ef950891134f44493487f82622402106c4d904191ed62c287b48773006c1dc478b85f24c4a133c2f904cd0bfe2f582fe80df1454037415f85ea057a13dc67104f5059618081648c331bf430c47538db646fa3a4c6eb2f7919863358f22804719cc01145e98af2507a279c35b13c912161c48a8e852717ac2f442898c9625d2121c6eb2f8908362c9952e830715fcbc240f3a41a39ea062c071000a0a240c1934d018a03cc8ca8873107a03b42f08d8b10e243b443c875123761b8441696370ea65e3c9c8848506962e1a079c28903060314002934d0af90316002934d1b164654439883d2d4603cc39e8213018a03b47918e19041a090cb868ca519f65d546bd42439a0e32bc66e837519a108364b295b7202e143c27983670b522c5a062c005269a362c37080c51b6223b46c94183851200142138389041a22f46c5919510f61e2c43890ed10f21d4443991bb107a1b843a48b1f2c6e19842f080ed0b7e4e44aaa88cb2f1e1a1c2428243055e0d2c9f486b119e62bdc524897b0526060a330cb1f0dc2304cbba8c248afb2fa45e2888917a5083639e8005267e362c3a4873d232a21cc8dd86e10afe21fc2f08f2311961a1c330820d0b26117c2be487fa5423094abc8c128e934654439883d0db23d3c3a4887f1342347cb868d0690ff2d34b868b308ea71b843a94803805e04fc812475397aa23b45e34749964e5a9467d44858d0e3782144c0712d462f04242919510f620d443c87510512362c5c7874917e6) (ReplayFast.packedGroup 6 0x447c39582e904ea0f849628431893a2c9a1f0ce47164644c40aa41a1a1422cb46a79447000a0dfc2bf8b190b26169420e8e47079e4b9c27f8a390e9a12c463a85a70342033c1ec900d04b63f441f083d71eb6216471f437d9a9e0014667837f0636162488f82e916b209d4b0f431b8dea4284063408794a6349c6958d23160a34943398cec802f021c0028349002e4c14184814d81aa032404b82ef0635005e04380050052097c00b808328660324069821701aa0df40138171002e053470288ac8843299c4fe8a63147a294c532836f27090f5e7f28feb085a38520e2c21b199e1e341bf8fe11c6e3c3c0be81c487372d845af8b5316ae20cc5aa421f86fe28e421841c58ef6253a0a3c36f123d031e50b8b71175e26dc0ac8f5a81830214b9e81050afe5b4a043c0050692195c04384212c925714060805b0612031c64a839b14fe0bac0e286cd11d9031e181805b048a0bac530814722121c2c96940c1810e1084ae296490cae00141a480c10c8a2c5c18882fd02e20f5c06383f31212087a1ebc6572c92571458b83110d9e0bac00281c4843f087c27d8e511ede12fc0bc83d7144107161768711249e1ce459881c4962f0bac182814921420fcc385872b09320bb2060c657000a0d2458b831105fa05c406080c707e6242451640c185d2030258bc2eb000a0d2418296c9029242841f9870b0e564424b4b80c18182285a210c0870cae00141a484212eee0c0c5958087084229fe002824114fd2056b2880df102929fe5d98bb916e22e5c5da836f2d51108632b812b0842191453f450d81c65d7a210c12b0cae2d12144c2351dba0a7a138c9b7212904aea238585162d03065ac865717722dc45cb8baf2efa0b647a140878cae00141a484212c9257145c3808700b60c0c06083f307364b4c33f870b0e56125c17640c1add6021e5c3864508425714b248657000a0d24043850d07e603041cb817104e204ac14447b98e7243f2138c21b0e72162488f8270872f00641cb428994362ccc50e8a2314420a245134271a5c609c417482ed09b258b474b8c5d24de2bb2286c657000a0d2448483110a1a3602043d5c52c92195c00283492d9222ac29982ed2c5a2e443dc8c05010e13ec9788499054d3016ae286572c920bb432280050e724dfc2ea8fdb09924afc0d08c052ebd1ee6ae286572c920bb445585330c8a0ba460480872fea09841c287b898130ba4ae286572c920bb4322873926fe175424c84c9257e13fc602c25f2b921ee25c8c21b1bfa444c24c9284970f00145588bb9142e2dc45cb8bb5168f0d8c0fb836f23c12cce4f98579143529265248ba096531b6c36e8bce8c8b1914bbe8bf8913f2ddc0ac8bd88843195c00283490842227cbbb830316562ca229cc5390a7a1b343938710913f195c0028349113e0c4436782fd0e2205c4392873904362ccc8fc869101092cce1bf8b3f1c0a28e421c489f8cae00141a482e9168e086c1888237170e021444f810916652e1e17e8171000a0dfc32b8b3f0f7238143228a22966710ac5944b2b96662caa5a3c6570e721c44367831088430c2488194470cae2cb42108161168b001459fc37f199e42ac8489007282a38da598d22d28112cae21a8e470e1a5e02594c6972d3e0dfc66790ac964f0dfc1e78b259d2a335a591d1ad119e586258bd1f92ae60212516cb17142d27eeabb8a2c93eb27d4abb89fa81b32ee45cb80d916b12c7e5b7815917392c5e5d88b71172e2e144198bae929f28f45338a53148e31844fe41df83be253a583c30122d10e562c2839495ff054c8d046bf8d7e5a6a57dd357245e0a8a57ccb6305b22fca57bcfcf1fde3fdc3548fd29487289c50782d9142902765dd8bfb17c602745214a8785f21be41879175028629449794087819e038c281842b010e0bb220bc0b3244d0ea6b5683a9239a0de45434215882e085257accc708a92bbe11888ea91f7160c47d497b8dfe25ea097c301025d2bb65b4820116c92ba69c483c508420f1c2b24ae58df211ba2d9d5190b664f9a426c59310992b6e0a18c0c91971bf44654ad795860d7c5ca4ac78db62b1a562c89d241d2a766ec85711b692a666d985711bad2a565f6857117ad2a3e12288a4946f289c4638a16861f0be41879175146e09149794a89a7ee5d5c69f4a87815a039253cc6e90dd62f7253ac5970dd652e499d91f094e32e6c2b88b9e94932e6c1ec8b96861f0be45268a49061e5de4528d63f2346502c19c80df02dd293617c92f322ea051409f927b2c7d2926bcb8a37946e58f4648963e946f0ce419b976100412796339867b16d10f5e50f8a1d1446285c1eb8a1893bf398c77f82871e05271650c83db143525ee180966c92eb0cd483483a9243a06cc151496f98b228dc0fc8ada929f04941ca49458bbe15bc8828d511a7d2386774852c8b971b6c2bb85ca8ddf1a1c399864b2f2110f698690c687e31b6c33986ee87af0f5c21e88e0828f01bc6a683f1028e14f2476d2c907ee14e2463c67318110db62c1836c8ddf1bbc34488ec895744c446384aa924f47bc86348f389c642e2476c59724c923362c088cc91d708ec32348cd8a260e52465d4d1023a58fa097c51d025d230e04b80930545222637f82f9061609148ba8b2d193a403c8d1833a91035c843099034900f095cb1f47efac82487419b477989f60fcc444894f2171)) (q (ReplayFast.packedGroup 6 0xf621386970049005e04396b5000a0d2400b86f5002a0c0c9ec803d2eee021c054818b0e2207143938c71018d062e0028349002e1bd400a830327b2457401ec00506921c3c00b8015060602a404386f52eee001401e818b018e5b648bd8170831700141bf924d032a09341e740c786fe5e8c667962514ce291c5368a3d14ca298c5348a530ae20d6c3398748807b162c01e817102e6558c0c5403d8b1600141bf9777007a0c6c126823e807b5ddc0cf4015815200141a480170dea0c4436a86d3002a37ac01e83bd2a2e031c20e405d89fe26dc84987a51c6900f60438005002e02a4095831105fa05c400a8deb06921bd438883230e722cfc21c84351472131ca048e04802b02a4043831105fa05c436a812b000a0d2400b86f50e1e00541758a610e564424b4b8499094249cc01e83e1298e5d1c0d0821e807b333c50b83232c49005600283490e1e005c31d80a9010e0c4417e817102560a8430f8015145a0174191803c80bb131c27d9409220e12743ac403d8d3600f40ca831714b231d425885a70a1233041ec88f31995005600280a9010e04ac18882fd02e2005c1a4870f2bea067c2c582a10c2e187c36986d5260a1bd4191801500ba4424b4b89ef24e60854169821126560bce24e85da802b162c3408015098e4a14b9c84fe802b162c89896d30ba2134c20e971d003a101400a8a3903290056b1280150fa50a8600280a9010e0c4417e81710256067c191823f879e28e463a85a707b238fc58e8f1482af07dc50b40c781c61e52043c0a9000a0d2400b86f5010e0c0c06387110e4e055c38085390a6e08b402d8ae70a2e27a20abc0050692005c37a80c70e221ce404383032eee02a40ab93d9038b10d41268160818f02a49be8005018e086c1a4870f002e021c18197770152055c0e28e0502e205ccab183972fea44ec72341c5aeee090437a81c5192a5374002821b0c760bcc26c824d07ae2c3411f97ca838b0014bbb86f5048e4b4c8b981c4847f334c50441c5843613ec3bc8b0d086d055e00281c4818f02a49be80c6829b2d7c5ce82d917c1031e00283490e1e005c04383032eee02a437a814d2ef232540b894dd018e1624395819f02ae0c6cb4c92e7091615a20cfc37f199e589450b414d800a0d243878017010e0c0cbbb80a90dea091c3dc92d3018e3df4b6c95631039031e00280c702ae37f40a692850635055e1bf8e0514720f3cbcc824d133905366fe85cd2f32391a043c0a9000a0d2400b86f5010e1c4439383110daa0bf46f591312e6d021e05480050692005c37a84310daa1b4c17d82fd010e086c0a691f9010a020cb2480cf019a0344083801d12fe096c0cb81912636323c34181571d2a2b2c5668ad915a650ec568414d800a021c10d843105fa05c405483231c0a28e4060d7311fc1021e0028349018210c4054896305fa05c436a800506921c3c00b863b0dea021c30f96f70f2a033c06f80e325c606447028a39033e16243dc88cf0e56136424e814c833f0fcc06384ff1c8d040691382a102024b72043c005069210c4054896305fa05c436986d50e1e005c31d86f50646067c174808724e6514c3948681097e126424e8b270342185c11f44bf919e21b46fe931f26924c6a043c5d7199e031c2c48086833f258c17e817105f61b5400287b907e6031c25f84f10e522c649739737033e44c41e744f1a226489c7028103147213fc26383ce897f1b5472391311e25031e1f980c6886302a4188423f86fe28e4b0f90ad146a1a1c51941a186fe2c94b12419f9c0a28e20a6d6251cb627d4505408792265e8c04382e9029a13640cf8aa31e1d067e4fd8a6c829b5b4c33181f11bfa4b8c4b491e51d6a30da078d40d1aad02a60a68149288e0c2418280050692005c37a80a90e221c9c39c8ffb21423cbc36b892b097e2cfa054c0050692005c0a68149288e5b2418483050dea1c3c85081a1033e03c411a861f1c8e02a427d91090862441a054c6f5288e05248508e47046a0014afa80a92212127411a8b2681e3067c0a486f52142051409f9447000a08fc07885912212441c7fd8f2f0ee2391c31c849d0eea0f8674a839b141d08fe0a486f52142511c00295f50b160c6c12683e109e21274884823f04ea2c9a1f0c6f5288e0524850858b07c20c6e72392630ba1067e31d831a81531434340858b053e06dc054819e8a1b162cb6981b71ab90c6e0028a2d02921bd48508005063644245ac850d09b2333c5dc9577172d08fe01885eb047e494c98d450d8b16052481c88cf0ba23cbc0db86d70aba055218dc14906350f8612695f50d021bd40028d5f1e5e1b5c31c8a7d279106860a68149000a0d2400b86f5060a4284387944705d20df48849799034226d472341a1829a005c00283490e1e0ba488481490dea0c141f0414d861200140a681a088430ba4978810f0a19068618280050692005c37a81a10e221c9c21082930ff110861848017000a0d2437a87110e72511c1828b2d2142108425fc9610869108610d94472d92108454f8bb32e623f120d0c0050692005c18483050dea0684a14814b11ae1fe20d0c00506921c3c00b96c906120c140d043e1a1425b2406341a18dea42845969447000a068410d8a2d05e64b141eb837f079e28e43a681f914b10bce10d82f286fb038c92f41a18dea42845968d4f288e00141be81a10b12) (q (ReplayFast.packedGroup 6 0x324bbb803505aa07c40b78125005a00bc0de86d704920d0400397a10c2a0a8c73c87250cfe31cc23584631411001e03f80070ca902a683680a90612401a073c6ff115102a6054944681b70ab40ec87af0f621d943e48ec501ee0a1c94181f705b902a603f84492e7a013c01a800723f242647629091214a11ec05190910ece1fec95785fd0ca901fe0278025000e01fc0849123009a424485580a9200d01fe8528035004a001c06d90aa809f01fc8528035004a001c02780db8d5e054c600404fac92113c8554035806a013c891810720ad00d6012800720ae484c0839277010a448c8039091006a429422880a9215500d6848906d004a01541979021200e08940328035000e47e405490ab08923c3c03bc4d91d8a022c23d80770ece1d82054c1530be22fd2012c02520ae41b400380a906120d2400280db03e200941d7872723f207040c990df0212033c8ed873d0712401c7629283111e1da43d39021214a081413090a91002157c72c40db83e241b40038349004a0ebc39291f901520c24153873d200e3b1482b828712de011c56981f918a502a60f8906d000e0d2401283af23f25d2c39e80551efa02a472d80db04ce0c440268063224640840848ab901ce07d478780651d8a42947d590572132022c3df84b32391036e8fc81f100aa3df472d80a920da001c1a48025075e5d2c39e8005088e153c7904025a0da001c1a4800523f207c4909810724ee448c188801900aa057c7be80a925ca396c13380e902c63cd2003d06d000e0094bbb91990ca21bd48fc81f10e221cecb9983092e9501760f88af2804b009431d80070dea47e40f887110e4a1c9c39c873b2e665d2c0e090df2426033c08482a701b60d0c7be87950abe5fcca93805c81b7009431d80070dea1c448fc81f10e721cecb99974b21be034406787270382047c02588dd0d3a35a202ecbeb113e0e6caa18f3e804b001c2fe91f92156194402e9447010a0154083832f2042415c7629007044a1ea43fb40078686036c8fc81f100ba057c02590df2426033c084826101d6009400386cd0dee1c34400952709d60f14af6400781b601748fc815f01d605248ed87110892521c00340eba3f2036c0af81f124260c1402e90df019e0424068826123b63b14075804b06121c9439387390e1e1c2c8e890ab042a2004ab8952709d508560e082a70212033ca4393030886359c25a82230a325fcc78d8561049a08547fc8e1116b50936829901d212a0a0c8a2415f83e201547be81bc8267102c84c40db81b61ce409987112d8a1be402e80a900aa012c2bf888a8267036c39c81f12e7a15fc2ed40db83e22bccb9940778fe64244a5a909900ee0ed409940a7940e12140fc8d3c80bb02140419447019a00640b680559ea205dc7874015868e1bd45088a1514260c4436982fb02be005416a921b24521d6c3184015849a057c00a8a1f14420d1c50a8a1306b6284402a8a1d0b2e21848c388952e622b1c45d8a1880ab093418886d302be37ac36a8347116649341bf86f5082a036c20d8a171dee1bd438887250e4e0a9c053936b23f20154059805c82bf09341888a210db60bf436a8347142a284c1ad8a1105ea1bb4459924d0dea17f43288017144e099c29f86730c3e185c91d825f05aa0a24b5b85931f121d3c44a88970fae1f440af91568513284c50882f5029e05b418e80df0f9e065c4058055015e15bc29e8b3284bf0d6c17a86ed290648a42c987e7049f50c42aa424d868e49345098a0f062228541ad8a1114421b6c33d824d143e33fc4f9824f0ca24d346f58a1b082a15c43a48a1c849f1b6c1a3924d142a19ec67f89f314260d6c00b9181143615c451b424d94420d1c92683110daa284437691991c3e285c50d8a2707b21bbc512401592124664b628014847f016c02a9226843f024c04c84a8842b11dc9fe8ec28423152443b4207849e10d20e2c67317bd068665885711979067e33686db29be55bc43383d10482212c6144195924e4f9a0c5c2412bfd05ce2cb85710a12535cad888951136206c41a955d274d05c636e94d48243105437d8fc8818f168c2bf861c81831bd423740a982e205cc00c80cd224500f691691d1265a1a7a003c03d2d920c24182870f0e1a005c3288347084e001c86f8449089e033c8e88261018100962c5888a800f04c40038a39140a28e4328863b2bea162c33480252882176c26c80a90402288a054ca8514f62a6c5508a5d149e0d6c2e54025947207c45118a27142a284c1ad91e0800f0dfc328863b004a001c054924d24e902a61bf81b7245a55c40549109249a3ad41cd40a987f62bd2003c63b0ca200940c985b12bea19a4003837f249a3f8471b8f51040e5252003c58b06fe064c31d81b7018e001c26c924d1d6a2bb2003c37f01520fec22093f30d2e04849268007214a42b471b90992dc64082090c37f046a098474a82a919ae429423190431c6e401c76280f523cd031e0db858b084e442414483fb0d2e02a422280c0815311542e884d32ae100961bf8131084e3b7488a82e906fa4424ab883fb01520092060c37f249a009201ecf832f2e2cb4184870d002e19441a3803d0bda5bd201ed797165a00f42f68120807b00f41bf924d0436030201ecb2d0c7600f4977842529f6359201ec37f2f2e097c098845509ea00f4054cc8918ea169c2ef97eb0fa5) (ReplayFast.packedGroup 6 0x67443c8bb908fe2eda0bfcb59177605fc0388bb90cee55545db43fb8d0e2eda0cec1532329004679290651caa3b7c8558ff5033a0042146d08d051a49a21f4c67f11762c4c153417f977205fc5cb43e186fa26d21d4c36507510f7e34486432a350f5e0d990fe82c71a1c0b143cf8bc223021e0c8950bcd0ed6343884e875315ec33e882887430fac32c439598460dac61a41a18d0e164433f81a086b3165ca4241118dd6165c28486dd2972116c449888324ca47c40e680f9104e12dc15e81110a89097e132825f13d90c7e1d9814b10ae00c4122831e86a73e0470f432384ca0b1218dc6f92ab10c5e37187e10c19094e206860704a61ff216ec2dd18824a1a16ed3030aa109be137926a858f273c61f42af86d62bfa03bc5e50d1e01da156cf7d2db2558c2b342a9aa3a315433b8dd480ef19c413282f500ed0a3680c969d0c0509be344868717ed04ee3fa877f027509362b08554841f125c27e858707e50286259847b08520282104c4c7088a21da077c4d701c9028607784e70141077e0ac8ade8343178405a938709b22a22083c1a104121c7439089e103be29c410782d906d6099434381070d825202104c28d04121bf42b789cf1e3e068413c834105f245d479794491499082610480bb049a09bc86a424d841202ec126868705b90a36104828d03be278448d8d28851b0c6c104815303421c740ef89e11a521b8c382887310f221c48dd875121da5e2c2d98be884df068416383750412337c44a824d0fae5d4a104ca95068e46340ef820f000a459463f9581183e068438e872104ca082416e936d0bc20bd434b83c11e9a42f4bc342098342099400291652b023c7c38e871b0e420c6c6948c8105ea1a14a9686f12f0e0d64425881706ce06142838af304120e5212fc6870e3a1c841a997870fbe1af444e9390849b372c2b88da6841f2fa42b88bd283bf2e342b88b88834315bc4e78f1f03420aa44168d6d016a19fca3e834103be1b4436986cb100a08c43f7935505c60dcc97d828d031e358c52294c083bf15bc78f82a91ada20b433f80b503420d044e7812d05fa077c07180e10b56119412f94cf09561bf4ae341df8ade3c7c1548d6d105a19fc0d08341139e04b417e820f08ce09bc0ef86ff0b5a37ec4028e3b055e4d5490e949f22220f0412641df939e19fc0ef882b0752063471d41df84125a5497d81df12ea0e52137c67f28fa02d428c85631056070cb4a83a51f5e5d8a107c56f139e06846b6882d05523c7c10786cd0daa1484b51882d1ada3c7c1ef957a841f55ec4d389cf0aca57dc2d78e3b0dfe51249aa88bb04761e1c02d80cf19e20ab20d0c2fd05521c8418b80bb03421bb454c832306ea083c0c292090fbe22749c88a9c841f0bf40d0856f139e3c7c4168d6d016a0aa441590bb0386082494b820f0742038c171928726aa09bc233806a87433abc4b389a6862f0aa478f882d1ada0bf42b78721076a435403886e10e0a21cc3eb8317058f29bc680420f85523c7c104820f105a35b433f856f0ad2441c23292fb2d2a0e9407282d7058e4d5218bc67f2bfa4824131818526aa4bec41542fd85fa35b2187c34711910bf641688fb05530c5c15483a1079e0f5c43890ed061e35d417e89bd0dc20dac9c88d5487af46546ba43cf862e0aa433f85d31e3d0ed66d585711b9d0e8678f80711aea0e6e33f85d2864734242b88d14855b18a4b06803285530c5c19182a918560dac1cd8a2f15fe0ab43438c4c87370c540094323989e15c462c43179ada0c5c5f28571179d0c5e1918f1f105a15bc4e783170e3a1c6c39089e1249a0e6c2b88b8d05ea1bb45f485e10d0e4e44083889504c620f4ad588af0a4a17e21cdcf1f105a15bc4e78317249a278419180b52b4a19fc38e872117121bb417a812d17a61a1c37381070c7618f41318d29115e4d5437a8247243235a2191cf1f105a15bc4e7831706372dd42b88b76862f02d4ad286f92f360be41a182451d62103c01d430f9a5e17a469842fd85fa29ac67a42fd8ae2129a175c6310c6a135492942dd9b5215c46e642c58bc21c7439092cd0d825e1a096c2dd058a04b216ec8bb1de24d52156cc550ae2312a154cc150ae23062150c6f906864a6418740a7814e0fa2146c591134e25042b242898e5e16f2143c58f029211c2141cdef2215097e4ea89a6849b071c846422fa43a0be4b5383412d4608bc14687ef2c821bfc1d04215830a1f52102c48708024afc1f996d528c64df20fac5510ab2147494741638b2e5274a6b415fad8a4c6427a88e8826707e42ba85c08213277c58d410786a61f7c44e950f2f0d03ae002873e81b705648b8874f0fa2164c3f394610ba902a62c593170b4612242e8407f8686005a03bc3752f0d019603891ae80c72be45d040558daa1b344fb404f9cd60c5c74c404d82de37ec0b64035972e51dc5584025800a0d2200fcba906d62e52003d1f920da009401a80a9000e007a022c2ad03b1007e18a8055200e0cbc06d9020800f02a403f973d009e009483691f9009a018cbbb91230892015484890a52042032406683270666019400386d1003e382c1118f0f008a01da003d1f900fe5cf40269123004a41b4054805506660324852804f21225ddc22480070a7e05a4b148c9504f204cc7624007815201fc8fc804d22460344012906d00aa0ccc19380cd019e)))) (q (q (ReplayFast.packedGroup 6 0x1ec01c9538849715dc19093a68143289c06c8bd501b62e9c0658b7f02a6092c05084f5178e0a645f9424b944e03645ea80db174e032c5bf8153035e422422089548143036c5d380d917aa289c0658b7f035e064c0a9908900861c0c22a84150ca9010e8fc973d089e112475d908320ea41e402180a081b306bc06d8ba7144e0364b5e8b7e835f06bc10ecb7f01b62e9c10ac0d9144d06be0d78b690b16036c5d383431802067443987d72376085438e8bfd17260d843ab836b04ca40cc2c9964b030a50d42b4421582a6036c5d38b6906c23174b1b41af868630040a981af17aa2fcc10a8299178d08565f983431802054c370935910e620f48dd8bfd062621920d7c1af0b1624dc17c814927ea4d1c0f6c245239506be1a182f922fa30049a38be102a643ac439883d048205245f989e50bf60f4473840db81b641ac1a081af1802079605d8bf2835f036c1a3906a81b7289c560873d126e060c06d81312b020d1c187800517f246348a393db0e2a2dfc60f863b04821a9436681e50ebe2fcc5ea85df063e46745b489e51f662f1c2fa857b035d060e6008ac103062f549ac8873107a2fcc023815317fa0c4c2df8c3904825a8c5d3418398022b045f98215008e054c0ce887b106a08745f0950b17d6060c0f6421d98022fcc023819d10e620f40a986e115822ff418985bf29ca09041e896a32fbe2e9c6728bea842b2b045f9804702a65a9c0f6cba703ee0d8ca2c8b92830707b439e818283db08546008be10e7a2b0449b800526b221cc40d8f5917aa161c0a5814310ae07b417d8bf30176054c1a096a321120c7c93d94d10ca9085660096a7008e2fca06dc0db2d4e2dfa06dc1e5068e0d4c5ea40d9819608545ea40cb81b6032c0ff8beb07120c5412580d90439036e1c4831517c2004c06d8c00842b08545f08b9306b60d5210ac0cb03ee2b040ff917d17d5032e10a80cb17aa2e4c1ad8762842b08545f08b93049f58d48bc97c2842b0e2418a85a3042a49c4125c0131801032e1b786ed0dba148c49a893117d6041c0ff932927422f842c9851904960854560813519fe0d8ca6596c101961f943f584790f3220d41b68bc6842b16149ca82151725092e1b786ed274216742cd88191046206c87687ed106251341c893390b820ac4868421d8a321ce42bf927101525f2206dc1e5174e0dbc18a853f02b25abc5f5857f055a036c5fc9199002e0dfc7a240db82b214240f28ba706de1bb406d881921da1f3441283192899036e0f28ba702b20dbcb578beb0e72036a0f2c3152b0200141a3830f17c2307c5fc8c7f02b21bcc0f28509103e206442088250a8a151c2c9859717d6451c98c8f3d0c762f1c302976f17e50796ac08be1061e2fe439d80db97e65d3c5e3917317fa2da45c9807786ba01da060c0c10e25036637b831501b22fac580919917aa036c0abc26f2899036e8cc8bf90dee457431d8bf306de225444e883d0fda572c5e3858909ea51040f893dd04de2ff45b4867f15b90366513836f062a03648c1947711362b0441a91811eaa2f5206cca2717e61b6c2c985192fe63df42b394050b0a2f1c6c5891f158103061a191992d8a005a01ac401000a2e5c5d980db04822ee40ab8b712c461bb40608017006a5b1431d96ff176d00d601a81570182005c8c08a17000a2e5cb118bb3177219cc06c821c818300145cb81572c46036c01a8a172eee03045d681490b1e4604bf788a303ca3d12060ca1702ae00145cb962317662ee433980d90a46030410ecbb1020e07fc10e91e48183100406d824117722ecc0028b9702ae588cb5480c11769055e5dc80db04822ecc01a840112161be4a69834305f255445d6824b0262051409f8bb5148a141c0ab8a4d07962eac2bb88e1176d055e17c84010686036c01a824117662ee437c824b176a242caa88145027e146452240db97721004bcd81571756036c5d9867316e21bb40028b972c4603645db86871dea08761ad8b8482af055c5ac803508025e6c5b886ed000a2e5cb118bb3115e098c8d28bb682af1004bcd8b71000a2e5c1b082d90b422eda06dc0350aee310c5d640d98db62eca01ac03516e20364bcd8400806b00145cb8ab101b62ec40fd84010dda0dbc10e8bad07f62ebc37b851102ae00d4a658cff0b261f9c35d824e87f72ac406d8bb1000a2e5c4e39476843b00145cb8ab101b62ec40fd85750dba055c22640db942e100439c8005172e2ac41b1821d175a161c2058baf07f62dc4b1180db05ea2e12205c21d175a161c200800515622e5c0fb873906c613a446f8593230e463c5b8421d800a100410e9271175d0feeaeb8400843b2ac40028b9703ee3d6441187ed2c6a2e1206cc0d902af24645d940d9800a2ac420080d90c76055c1fd8bad043a0d0c1848017080b4dac39391dc843b2e5c5dc8ab106c6100438b91471fb22ebc5d888630f8a0874af986eb138e15d48308df324c9055e0028157172d0fee0028b9701b218ec5588c390fca1004a65831b16e103660028b971562055c0028b9715620d8c120840101b22ecc5db956f0aea15ec5d887b9175503665dc83fb01b110065dd817f175600145cb8bb70cde100455883631c7110065db8bbb00e20014009840104820674439883d0b7e2eca200c17f176e2eec0388bb30dc253941e88f33136d05fe0028bbb02fe19fc5d9832502a6) (ReplayFast.packedGroup 6 0xbf4bcd8a1104f609940f2821d144219cc06586db142a28942f0819f0e46283c3ef815114250bf613d82651442032c120956f144909f613d83b903c909ee13d80152d6a041a132c1e514421924514863d14460c3c50a864b006a18ec13d8a1f043a19cc00a80cb0db628948eb826504f21a4c17e880b112a535caa58a1d2ab62842132ca2523ae07945108649145218f4511830f142a19cc36d8a0f14260dac191826484f70794510827b04fa18f41f586f5144509f60f2827b07e2285410e8a21002a284c51291d703420dac507832304f909ee5108a250bc208740f28673002a28a432491d70dc20684032827b141d0a261e8952a843b079400a8a2114320da451283c1143e0a241fd8149043a24248af865114450fee0658a210ce61b6c41488371436271489f907b006a466451143c194320fec51281e5142a0da40658a21158e22541e083432a9628421e0c0cb1442079433986db143228942b98829106e0da400a83c1143a460450d970d0c761c5a1e0c0cb1442079450c8a25158e0f021fdc36903ca00545108005068e56041878cef143a288cbe38a1a85130a2400a436994420794339801501961b6c5148649232a21cc41e8ac71016287c2b78577143605242898369051647dcaff42898aee5ad450d401580de2ccc0658a210db607943398289002a287c1fd83472b021cec53a8a1c8807567c50743fd918e00d21fdc1e5002a287c510867313e6032c0378a1b111a1f9450a8fd5142500560f28289002a0fc450a4289944219cc0378b3301960a2451443f18e7a28841a3830f14464f6c1208022802b28840f2867300de2ccc50d80cb0db60ee45148739110620841f886f5233200d41ec9327143a3d848c783eb0db6220c410913524da09043618ee300290fc60378b3303ca0ee45148a210ce6032c36d8a230542568c50843eb8c7645721dcca210ce6032c144c6492c6d01be4f980cb14421b6c459806f006a001450a82890c9a011c17c86e1232a21e443a884903ca19ccbd892210af6287c50c851311b228744698a2323124efc34a937c851301bc0028a1513e628a41dc83eb15ca287cb988575006a032c51086db03ca19cc32584e323ca0a24a1743eb94520ee40378005142a27cc50881e5006a2884325836f0dda0fac39c8a1f09c6028451243eb9442079433980350db65f8c50f8c17228d0ee61a18a1100de01fc0028a1513e6288436d81e50ce60dbc67f8a1f0e720ff2037c3b900de0fac5148347068628440f28a210ce628544f980cb0db6127c2268a2323325cc21f5c3b90196288402381532c6e0f2e33981e480df0ee451083cb1452011c0a9806e879728841f583cb0ca21b54511919d043a28621e5c3eb24620f2a1f5c0cb14421c5c8a39127143a287c0f283f114450f2e0658a210db619440f281c5144501be1dc8a21008e0be403743b993e615ec9c78a1880df465443986e101962884459870729c619e45078a1900de1022065ca210e3e0f2c0658a1b07d628a41fd919510e620f41dc8401a69a33bca95814906065d421f5c3cb0196286c45983eb13e6163c9a68cef2a56052460e834707ce0fb450a81a914550fae1f58a190196286c5108363142a0c3c10e8a2287d70f2c0658a1b07d654ac1dcc9f306be284a065c0cb14420ee4511863d03c90ee606583fb14520c3c1dc43fb94420f5e32481e48197148c1e587210e3e28841eb8a2907f628644e286e5143a4654439883d1202572c0988a230196296a1fdc9e307ae28a433f8a2103ca4f5451243d78772148c38f8a212b021cec8c6830f143a28445118a790a12177c509835d06be0bd450789f30ea644244e243cb800a0ee669c8a1484cb283c5128a1306ba09944f686c5269d0b761e89102843b079431e85df043a1ce4344910307a23a3c42f883b09b243b4a7e92a6843b11b40f28a1f1a1e440c1e8979e842b0d0c54341e580862e9c01c821516fd010e0218c012b022f841a3803916fe289c60f95ba8073010c600918d008630041a19175008630048c7804318025e6c3938ba703ca2f8437c834305f200e45f58937144e07fc7ec821b245a06c428c85ad027e0b740e841fd8a2208c445a41e580722fac0f28ac103f60d8c0fe838f26ea1f8a0fec36b1725079629f804318021be41a182f9126e4bcc8ba8145027e58fc528822d187d010e01c8beb03ca2f842cb81fd033a21c48768043174e46445c940438e0607f40ce8873103607945f0803917d65a9c0988f7f17aa34b402141fd9c8a0796381804303fa2e9c0f281fd174e1c0c49b82f906821bfcb5196a702a6295409f85192892400411886550d2e53045fe87ef1c9907f601c81fd17d500e601c821c83bb07741eb415fa332057a1b6c4270c890c862bb852c863319242014299804e200a145cd2d05e1092e2c78cd481b30d8406c41af8bd633a20d4c0290771060e3358d4a82b71a5c304413d8dd61cc2025c04b1ab103a628d813c81b70d8c0d440d98cee0a2a065c2f901d10286335885a80f71bcc0ad40398072575c021c183144d00e606d8ba7035e03645ea8a2701962dfc01c8ae5180100e60d780d917aa289c06d8ba701962dfc01c81530e06573a01cc42701b62e9c06c8bd5144e032c5bf819d10e6206c0a981af032616c484480431c5e02845f0850904962f1c27a908301ea13b4409875d2e8a)) (q (ReplayFast.packedGroup 6 0x19488186ff0a2208c44788e5902d250cc758406581d2020417c86ff0a2223c408a80e9010207f417c86ff0a220014a2588f10bba5f7c075821b0482377c32c80651fb903ae28886ff05f2020407488f1037101961438b0d16720192074c58105f21444074853b28662b6a074c0810a2253a400282f9277e0fdc33f911f01d2257c56d40e983fa248439f4081a302020407496a325ae0be4288809b02fe14d4282823f1abe03aa11fc1fd25ae1a5c6f38655038e356c10d82871fed05fe04080e925ae1bfc2888729047d03a696b82f90dfe14449b582b526e2512cace872907de0ab447b91d305f9020617c831103fa0be437f8511010219fca2580e902fe466c14686530bda4754bef84fb288e09b2146c00505f2357c56d426d886600d20bfc2f90102512c37f867f02fd08ee34b828c82ff1ca40a484812d7103a617c80810cfe1ca437f8511260653d429a408181d223dc34a808105f2512c07485eb225503a617c80810dfe03a2075c51104da2912040c8f703fa0be437f851102d205ac07580590102475452283f7006608ec45782a5110e58b49798ddf074246e4991817f2c761764a97834f171905fe176817e81d70454bef81fd0dfe144411f80eb1fb508fe17084ae83fb08fc17c936b0dfe5e6ca1981fc847f0b5c17c86ff0a221ca4393858d0b1e14cca2591d505fa4624ac1823f11d90bf62f68ce105c3006c47542d7a5ee1c9c8c74081a5121a4404042b587ce4dc2159ca9f002909b613682ad82d21bfc28e8e59160d0a1e25d847284db00bc0a187f084a71474180862d12f5090e91a83b084031bec75b40ef83c603ba0eec1dd259507e62228ce683bb134c9778651225d072e067924081e75dbc361832080470d1c01140b98cea19e466140b7816e4a3405c40bd8a3a4c4202ec6170c3e184405e8638809f4a3c09389d080870a9c079829e80471cec00287150d9e1b3402e906b004636748ce825280471cec027918d0e3200149ed82410086008c0fc805d1e4e1c54367830d20d6072c35286890c761b7c20490fd0eda362c0ee83670e66080444b84d9107e11541ff860b0bca2fc20eec73b2532463460f88c918fe0b5a0e5c03104f62cb202ed3db0482013c39d804300464a645ed93db0482013c39d804300461a2438a86df231a0174a6b96b10e6501769ed8241009e1cec02180230e321c540ee863b0d9a4a640e58be500ba2f3a0e5c689000a46746778be5113620d444c87512ee6072a0fcd3db0482013c39d8043004646345bc41df87a215bc29a8106809f1cec38c863b1192077c9ed8241009e36940fc85bf1b5907e602788c903be1cec38c8daf0c761c5436f883d030636b2027d3db04821cec38c80050e2a1b3c186918d11923c9c121906b03f218ec36f86cd272e161c136831f233a0f443a18b212c32164c143804f197e2d0c54b8c5b218a361a027c3ad107643b40274287999236445a58aa1218a318a027cc7f0e6a0d9c1d582d515aa1f1c89a804f194615ec575404fae2a013c23e8cf684db1cec94c918d26c1090e0fc81df0e761c5436688c9253246340028243233a0a1c65542438e7607e44649299231a09b44648be70ae61cec38c80050e2a4f6c464918d03f2077c31d86df2532165c1568cc9197e31b465584e119de456c60f8a410d4a1a0cbad82432eca421a156c1f90e76077c4649299231a094c143cc1f2b762a02129c73b000a4f6ca5096ef1935077e0ef81f98e764a644648bdc83bf148c0ee873b0e3218ec464850927b6090402e81f91ba637740ef8ca904a636420fcc8c917de1cec46487190c7607749ed8241231a142494c867303f2094c136cca3183e56ec53b425387b655b419041f98e76232438c863b03ba4f6c120805d0a46077c0fc85bf1ba107e62918107108620849d341df8e761c54367906b0f72367202ecf7f103620c42b88597273a16ec1b3805c83bb1cec38a86cf242d05ee7af8e4302f63fa20e9ca0103f2077a0d1c1e52e622bda0cdc2bb04a5061e1ad97dc82a307e41ac41159cca0a1a03cc6f7060a0d0c850815100f2195a089c1dd036637f201fd0890a7e0c5404a8097012602647e0904d1dbe00fc7b9832f065640bc855834f0456074c08a8f250226066c136818703461e443d8971b0bfa2c2208ad0890a7e00fc7b98097209a0cbc19582b3012a0d3c0498edf062a0c2481790130f764f0201fc0931dbe025c82680951f82422418a946d0f0647a401f8f25022a0ca4855834f056a4f041849012822b02547e0946d0f1246f404b904d236640ba01fc315012a3f04a368789237a1e0c3b281150132433c0498edf012e4134844819b007e0b843c290d3069e0ca4817886f16120eec1db85fd2196443485f427d8db64a8a13dc587161e295a132c679107a15dc1ed887f14b50876289919d1179067e12282a682a31b34288807f0e29032e39c8587002a463c0cf857b019600148af8aab24e22adc156807f2b75032e0a896b523164b4488183d103ca5e7c06584d90b2650f20cfc1510e4200545e18bc10e72463c5b996b51566067c5cc834727b6090401181e4833f07dc1b791e103c9054639c830f0dea4a6c38a915f24e201fa065c7390b0e065488296ab07a213641ff853d0096115200aca21002a079410e827b04fa28a4065873b061e289451191090805032e00a827d1452) (q (ReplayFast.packedGroup 6 0x3f2c0c6897903fe22fa0c6c08f02be02c4044808b1d5a06d40c6955106fe25741ba9044831b000c0af80890116023c0588ead03663f2c0c6836b046106364a9894903fe22da0afc003011a023c0af89531292251c9bb87d70fca3fc445b415f82be0244045808f031a25e44c380d90f8243b442295111305063600180af02be0234047835d06ae1f5c3f287db10961f0c3ef818f031a089a118c08d011e0d741ab87db0f86022c06c81e4844f022c04789eb01b226520c7c091011e16d41c7899b26c626520c6c091011e19c433386b90e45057e0588089031e057c0c681f9836a55420afc18f02be06320c7c36f248906364ae836b12b5057e045808f06863a8a058c0890006022c462877528e609cc06f818f0ac649cc37b86f90dea05d41e2892902be02c40c6872f1d36181c75f418d9d923b4c73b85410961057e00181b505c1037634481e48113000c0af87750006057c462808d04e609d40718031047a501c98d8929078a03740c691b5011a3eb4044859704ed06368da88c5011a0634303872f1f0d06368da808d0e5e3e9206ecfc31f16181c7db40af811a022c0478991171a254c9bb87db0f8603644ed4089811a02440478991171a254c4eb93770ce250b43324003800602bc06e8585011220ac0e1830700d2119c0f140dd811204b4ad2867f2212063457d80dd0ac6119c01d870b100a08c457040dd8122022c7608ed70e5e1cb406e8687044e266a06ec08d011e260cb0589948007000c2c280af011a022c047828f052a07e473e81e101ba3a0a0fcc003051e0a5405780910116023c0c6827f1d524d5c76080dd81ba07e41134295820e023404789a5171a2f344ed867506b64ddc36e92c0851f266c15a899084ef263c1b5898083c70c2401d4003815e46040f1818d0a261614048808b011e0a74754934b243a2004001863f09a63a7476680e312521bd44ac41e38b0a07044c681e31199089e1b58986815f089c13b80b50b0a0b14057899b011a023c4c393770fba1f7c41a889d10c2274c8c082dd272902be2c280b5011a024404782b5051e02bc7dc8f931f520b249ab8a9301c2576a057c08d0122023c27080ae851f02d414784e106d625f2147c08d0122023c7dc8f93052a0a3c268947d1f363efc3538fa10e1e3ef2162c48d1ae61ef215ac1f91315089e0468091011e0ad411380b501ba07e44cd8987011a023c9bb87db0fba1f7c4068835113a21841628fb513a64604b0982dd9386164c7aa88d4858b02d406e42b5816a0a7613b827f81ba52dc2b0808d011e158c0fc899b130e4f2c9bb836b13a61f7c5624277811a024404782279322275c4ed936310aa1f7c9bb8b8c83f30234048808b011e4d4c40491f50512260c9bb899481bb0234048808f131626cc057c9ab26c621543ef937712f902a61528091011e02a4afa80dd052a412cafa8295015e15840afc08d011e3e52057c7390b160a74057808902be082c44381b30f6a00c4812415f8b161ce42ea40dd8e724424048808b011e0374b6b8f67296e3a9c2b1856127963ab40928e690a82263c4e5898113a627341ad836b04fe1a1c16240dd856a02340458e890e724424a5b858b031a158c2b0935727960494a468739221252dc9e584d1243a387c06e80e308d206a413b40dda96e022c23583cd294a24a4058815f03f2037473b41f981161504769872f1d7d057e4c789cb1302268c4e989b907b615dc11340b19d3e3b843038ed081530a94afa80a905ba0b840fc8495093a1284058815f28d2128a170d64504ea0bec18842dd8d0257d20fcc08b011e3aaa0afc08d01223eea054d5f50e7202a40fc82dd02be3bcc24881b1060d07e60548149028a57d4048808b011e0fcc1fc849109425dec75440a9829204c4afa8669015207e401a88ef1222245448283610aee0f5216bc42d006907e6afa87390b160244045815f05ae06c42ed848b1da9057e2c581b705e502a62c587392332354c16e84f51de6057c3318455110e02a40fc42dd8e72162c0a282dd05ae06c42ea856105690b76b76916a85af02340458e88856b02440458ed4855b250c376960a854b008c49e428da85a4d8a144c0910116023c9a9935f26c509b6013802f08125de211fd0e110a25a1210ec35b1711066e10e823f017634b40cd823f01760674439883d02a6087433d809b048206e616e85fa833708fc05d8153062a1b8410e81b90cf609e413696a3000a5a9c1a08a5505f209045858249084e4b5c9059101119640641118b3516761b0c2f183810b2e066c2a1426d847e02ec696821c847f087433d870304da0a240a9819d10e620f40a495ff048208fa144c26d043a09e43818349180509b60dc8aaf037219ec55c84f3155908fe14485fa843b08fc05d82792d465a9c1a08241161604c417c8153043a041c33d86e1033a58dc880920b10e60d74361881b0a52232c681421d820e19ec13c832502a61bfc11f96a3000a5a9c52a8c7d04822c2c098824906ce08cc10e920b06ba46548d788730d86206c2948d03082a43d211fc3251a8a08760a9810703fb19ecb1b41b98326011c33d81b906ca054c1209637032615d4b519731173e067443e87ed0c6e07920dcc193008e054c1b2867b295615d48ca8873107a16fc5f4417f86f235ba075c37918d503a671d819e81431bb40504081a3020872032c08105f2) (ReplayFast.packedGroup 6 0xfc057c3430cb9014e2c585d080a302bc20f403f868600140c48434802337e417c84c7258a4be4008805100a602bc01f80d504b2574c2a581692312188401982d309fe49cc12380b30f5502be17c913b0c3e152cae9403f8022131c28192c5011a4be40088005098e1ad4028834305f200fc072816b0b52574c31580ae807f237401f4053800a014c06a92f080a7001402982e8815f10e40af90d880a7001402892f9258a004417c80532c62152cae9825905dd014e002842125f24b1426382f90bd61894ae9816902d600cc4d8824712460f82028c00500224b7400884c7011a4be496282f900a2014c05781e7016e043c12485eb2891043e002975f15f502de2638011015e427c002972100a6023497c834305fe00cc08f95fe815f02340088051000a5c8497c80af016e0c2403582ff26ae07842c8858b2ac902dea3781c30b9a3612057c08d0022001435a92a5021e004426380052e420234028812f254a4be435a92c506860be405b8adb2f2e049c00a4053811a004402884c7000a0cac19492f9258a0d0c6fc82f90036014c0578117002a049c097d75f054d049e1b3914f1d2a049c0a98b6a824f3a545548b6b14622d5a08bc005011a004417c84c700a237e496292f906520cac02980af254a1ad4087c309016f0cac07e40af828a5dacbc681bd0b2228ea029c01900365c840f38cdb03221614057859525ce3982028c05103ce517c0028113065604ea028c0052e420cac97c86b5258a0d0c17c810f024e014c028830900d6045c3c780b680a70d0c35a8005258a0cac08781272e4204bc01980532bfd049e97c83430cba017a087c0052e424be48578617002a16dc54f4011824e043c08681030d6a4be4962808d06860be4002813906124b0cae9854b0412004421c815f82a6007a09dc6b501f904e609386b525f24b146fc8005021e040c06782f92586574c2a596310412065cbd08e9524de10e2093c10f021a040c06780c90d6a4be4962808d06860be400282570c3e1894194832f022e5c94093976b1122323c74a8439072a054c1594127865e043435a830901fb381400a408d81fa049c6fc92f9258a0234002972104a60be412b86250c5a00ccb9290f911fd049e6fc92f9258a0234002972104a60be4a68854b024e07441854127800a5fba07ecdf901fa0214068841f083a0234bbb90d6811b0be49b9808d066d03f65458657151637e417c913b0c22187cb0e8f3729a207ac2a5816e81b31be430d865a817f1df498440b1a7ea24ba057c6d10a32133431840a9a5ea0ba2048c48707e9023e1938127251d02362a5862c81172dec5ee8be702b21dac2cb86c7242902262648556801b2d443438b4e8007037c1bd940b066900060008003001a1c140388000801b1b84000400390e646ec0c08873237602440479363125900061528905000600040068363011a022c45b81f70112250ca6587e50f3206ac0d3857902624df44a640898002000c49e834301122b944a940898002000c006808d011e4cf43cb91f526ee251a001c00d000607dc4584003801a0d8c046808b000606ac0d3857902624df448a40038f3a1fac00188f529960032001c00d06c6000449e8003054a0234045808f0df2079416c80d905d21f0c3f4838d06ce0d0c17c8f9726460ce2006c00311b5002e0fb801480131b6c9304001800227ac00082a500120234047898726ee266a004c0010fb6212c07e40018006024404780010012239c146808880130234048808f0aea002499e879b0f2e212c8fa936326ee260a004c2a50122023c4bc899506be42d44c940018122023c004936310aa214c425879f0fbe203c00680890002002a044c003054a023404788e326ee2392006c00d127a0a944c587b913210036048808f26c621543ef893d011a4ddc5c687b912f90026152893d0006023404788e7130626544eb93770fb61f7c406889d2bd224a48cc899f00121ee44d540098122022c2bd95e2800319ac006800900020234048808b011e0d8c2bd848302e24d4485a81ad0356137c0fb813b07c5002e152800311ca15ec337893d0122022c04793630d0e0a244298991101e1ce42bf927126a2263c26c89930dd617442f0884c800724f415280a900060d0c001800b011a02440458eb903f23e7a001c00b00060244045808f06fe0224057894712b60dbc8208ec1130e0b6482a82bf247102be001800b01120dfc04680910116023c9bb836b0fb61f7c7d38ec11bea1f0c44e81b503663c347ef80bf2e2a02c405740bf811a023c9bb87df113a164c05f896d10c2584c4b540bf8b26023404793770fbe22743ed87c30fb21f441b581930dda02fc4a995012c26254205fc2f5017e0004045808f01b2057c08385b50a4604e20afc9ed13d50226046894912f226444ae835d06ea48243ef889d23065cac2c99613131d002e001808d0112164c005815f129225e44ae835d24124894b8a415f801602242c98003011a022c04780af11fa4ddcb0587db0dda1f0c058c0d912e502be046808f055a251a005c00b01121584046808b06865e6c1488e80801702242b0808d011e002c05783431f1d02be4bc808d011e0dfc4ae83751f21002e044856111fa164c046808f2c160dac37486ed0dd63e441bf81ef07060b347c78f850656002c7944089800602bc04780b102be02240458ead0366))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf407184130c66090c1c3417b834a1a9c0bd408985c60b944b282130b164cd414d81c12b6e022428741a9806206a2043c00f010d031e10980c6835b00140d5c4db0075069e1228d4e81d302d4002867f09b616b42d595a501d1063e7238455006906368cc8bdc83174e3c0074189800e3f82006c8951062535ca85800c830313bc285417181ce0852074c0e9006505be17c8a552d460d0493d94d082c32bdc0f2415f804e341a0a2c6d10af904ee3398c6e81631b540584139800e3f5a060c6f50e720302097c1490496145cace41278262062a08cc37103e5005e0078016822f0f6401a41118db6127a087c6892e0101e600780172fbe01e449040f193ba5a8c1228a5501e200cc9a48d8a81e35a8c8c683412d4e2954334802f024604746c5822f2776350487d8c071522054c0788c8d01f7195484440f1a2ce599cb44837b0c260864140407980fe1c3c03c40e7ab1a003a072cbf517ae0f6c5e440d9844a470c31340d786b65c7a061d7d3296244f205bc1f7049d02be7bb927480f707dc7ac9457299501561b787cf0fca22548ab917100f60e347c4944d057603dc2cf8054807f1a2437488291dea09f4a179265107e21740ed8aa50d660ae401f40a985b259ca009c005001e004a04ec5890be613d410f409189964a1203ace6d17ba0116022897080b709ac58440458bfe0ada013c6890c7a177c3398315033a0c5c95583df24162bfc43c804510921d443d881192a3212cc07d802680b319d448b40018002044202ac0010f41014600091c6807f0004b5040278002418a00ec0010edd003e007803480231bf4452400f803a0044013800f2eee0d0c01f400f803a004417c8051001e391a028c0270686007400886b5007f19740b04027803a0044525977725e5007601f86fd003a004417c800500a2009c02a936900b2047485085310dae22045224055815e0142013c0af00b61bf417c91d527b218641368773004e00ca028c03f2c9a00440d786fd2c92007417c85b721120cbcb308633263e0bb42659205041e0354028829300aa4f6403a40558da20be4015403f8cae00fc1a18717150d00fe17c803f06220be400e80550666475401f805b27b2009c1fb858d03da53aa02ad175007f195c1b6801d007e0cbc844403f8cae0db400e8011007e0cac11d403fa99e007432b964906da004417c80050666475485094f505da126496f873f0b8e1a5c86c402bab1e0c4200ec01d068600fc015865a80a3475434a90a080570144015803f00aa0be49a386fd2141015600288ab00b21bf417c81430a62015419f97211489015637e82f90c261b5a01fc02b003a0d0c00882f9007e1bf40d7805523aa01d41889649000a01641fc93470d2a025c04980c901a60b9c10b8e97153e22e203ad1d5000a57fc85094f50d2a19fc47b4055803a0d0c2db403f805600741a1964900220be4176803f065a0154b248ddf002a428406140558ff24d1c18883c3012100fe008964905da00ac00e834305f20c54028805501ce00fc000964905da0aac002809d01e222ac03583bf1bbe40bc85590cb1caa3dcc80990cf0572005403a81d703b212e48db409d800a4d1c078962d2c9200145678ddf0136005454f810d260237f4baf809c807f00c401f9347012359240028ddf29ea126498082b280ab007417c833100aa097401882390ff200fa02ac01d00a20cc402c80112c920bb417c80d501be09548ea806b0d2a00cc9c992fd0122048c99840518e8200ae00e83432c920044184802b0d9a1bf432c8ddf05da0acc0028b312226387c6b5402b85f200ac00e834327b2016c8ea83f70b1a377c32c83092c920044002831500a249ec176849925be1cfc05485cf2c71014617c93d900b647541fb858d004e07b2015c05b05f24b4c00e80110056016c1a182490cba06ba015c01d004e0c2417c824500565b54758402b85f202c4964402780b6001401492e9049219fc4af401d85f2001400e86fd29a20ce4b90830b0dfa0be4bae93d905f209b200ec2f9003a0ce437c94ce803b007432d82f9004d007617c801d004f1be419d91a32f3500766ef9088802300ac02a8011077a37e417c8005004e0074b908eb10eee00ca00ec011077a001417c8df900aa00ac00e80d7083e009c19f833900a21894878862d06865c942cc80b7073239ba05bc3bd000a5be41fc401d804e0ef46fc82f9000a27a402d801c804f0ef46fc82f9000a009c00c80b72e8e5714506833f0c4a229206bc0e3141a106cb9740b780320e5c0328249285100ae00883bd1bf20be4015961b016e152cb18402b8da200441de802b016e006408e88ed072d00ae008805502d200ac97683bd1bf2001406b831b0da20194ac78c2f05ce355a06bc31b05f200143f893d92bfd00ae1de8df905f2001406b802b2271015600883bd05f2001401680550bd608e4b1d841f25660384506833d0686196c1b690d880ab00b4b2483bd1bf20be402a80b70a961b5a05bd74701c205ba02ac029077a0be400280b701b203942c79181029214dcba395c5141a0152072c0051bfa086c20f939b0839036600d9232816f005400d83bd1bf20be470286d70a620fe2046cfd1002900fe00d83f880573ac400ec0592f3657fa008c011006200bc17c802b078e007452283c91c16108c06880851c1210d400882f901b24c0a008c08d0022) (ReplayFast.packedGroup 6 0x20f407683d307ba16fc370887121da46ec001874b04520bdc0288d3327220d34bc74051833a21f43f6887121da054c8c8963524520abc62484c301ee073c15889af00a100860ce8873103620f40a9870301e6049c0444011800601340ce8873107a054c01096a30482022400e824514aa0be40a98d8b033a21cc41e82410bea17746c989ad004e00446c7404d809a000c5de404d809a000c09d819d10e620f40a9809d014a02cc5cd835b02be2f42059d6a3048216fc9d48dac814b0be400e976d033a21cc41e8153014a5a9cb51813f048209142df89c1187d029610e8b9a813b0be4026801d2eda000c09d819d10e646ec41e81530db22b1c4058bcd008646145e980ed0b7e11d4120933727d2357c131860105fe30fa026c00302760674439883d02a61b6404d82410b7e0134950880a809b000c04d8153033a21cc41e82410b7e1c8405d4029a42647e415340038006004c00e867f005213d4a7f4029803a0c940a9819d10e620f48dd82f900264e3c00183e50052136c59696a70db2041c06c40298cda17842df8241062230a45964003864a0274009938f05f200740ce8873237620f40a9867f0e06000c33685e101da16fc1e8824118520c446a79227016600cc091894b05f20c4408e867f0cda1784614938f1a9e489cb51845f266e098c946810125d60b04ae9865519c600a2001c703003a0c940a9819d10e620f4009809d009a4e3c43e87ed0cfe1b64001890f27fe036438e8abf111a029206cd3ff10fa1fb443a8873105209f4be68a91169a5edc68f4003803a004c9c78703064a054c0ce8873107a027402681a7000602cc01982f901e2036424983110246252a078c703003a004c9c7832502a60674439883d013a01340d38003016600cc00e80ad002619fc38191730b061cfcb5196a7068247b49e9817f0b8a5ab42474003803a004c9c78703064a054c0ce8873107a027402681a70cfe489c06c85830cfe08841238033095a45cc0c084f70e7e5a9c1a080eb023a4f4c80781650006595a06cc01d0482067443e87ed10e6206c41e815307a217dc2fd86c30e3a03c42938b2f014b2a0c68297b71a6d013621382f9062a19fc23682790326164405a803b2eda0d0408c84f5225a019c1e895a50e8e00cc1848223033e22bc034914d248e078490e823d0382158c02691890caa02942fd8c111521029607c80d91e5a4464052411986820e6a07ccedb1ca23cb474240d99d8e380c75082b901ea036204ec013271e00740ce8873107a054c33f8095012623dc461809d048216fc468898513b257044cb96a71f060dcc88340bb9a0a2cbcabc8db080530f14014873f0912114a014c4f508ae47e40334021833a21cc41e81530051007600e80bb033a21cc41e8153004200a607c85be804304643398029003a02ec0ce8873107a054c18a87032d465a9c52a834104822c2c12489991f3217ec80c82230466016c81d86550dfa05bc63e837b02361edc3ff817b0d06527c010417b82a640ec0ce88790ea20c6481e92af0c2e40da08dc19d10e620f47cc831504a10466014801d01760674439883d02a603e42df8c6481f30904b5140298336007405d819d10e243b400996a314aa0234bbc824906ce0dec1bc802912664d9c050c3410e7a3c6495388fe811b1cf4b51834105f20eac5859779066a4944bd2401d8142046c1eb8325033a21e43a8801d2a92079200ec325033a21f43f688790ea202840cd85b101f211b4009842707ae046c046817b002a079487182d90d1a1a2c8b084e50232204447c801c82370284192819d10e646ec5d281e503322e0a050c08d0db2004c05085b1064a06744398ac716b64e3c08380e481432d5c0508b5507ae02348ca836b10fa1fb41c681a5023603e20d2d54518ad046e0468b5506d60f5c8ca887d0fda0e34009938f16ba4684158945901ee52fc26181cf0b2621c48768873107a07c437083cb09ea50fcb1b8725052e0274a7f917b0066088c08d8c6501da1d2c1e983dd05ee255c028411ba7222d9a07cc0a1064a5ad40ce887d0fda21e43a8887307ae0be407c8b9b04ca2e6207cc3d703ca004c213811b16b655248718ffd0c6e12dc07c84e5057a0734408890d0039046e1328b5d1e3a3ff2050c047002602849c7809b04825fa40ce8873107a054c0dc40a181422abc0508aa9008e05ec55640a1808e067443980a102365d342bc8b8902f7067443e87ed06d63ff401c411b808e046c2bc8b5c82370674439808d0db2039662e880a814306744398b9b0af202846079579186502860a981fd011b0c940468c1b004e3082046c08d184e175c192819d10e60be40a982650236164440d883d0e420284188976b026204fc29485072c563bb2050c2410b7e30c2046c6e107ae004c38f870510e620f420085d6811319e458a40438e7a162c02191f900965992021c0430b16022410984a50f5a1184046404381121294287800500460d9c9458965008618ec16180c52b6e136426484f901d607945c080a117fd010e02195b70a1e162c00280890426008c25287ad08c24a2c4b284c909f20acc075807105e20392021c089094a143c0f7858b000a084c01193ef266a1eb4230896503a2071c00a81a52b6e13e44998e0501d60b3418482f10c66010c9e2817b03c9074604484a50b16084c3d684610565069625281ef0426)) (q (ReplayFast.packedGroup 6 0xb3c31a411d823a00b4022929b0e4e10fc9c7863b0dea457432788dd240a0a4c9da411d823a132431d802d008a1bd48ae87112fea081439385af250e4e4c202411d823a18ec01680450dea457446e8147077a5b9c288840513ce443cbfa91890f65051e01695050c7600b402286f522ba5fd428982052cae05ea08ec63b005a011437a915d07de36ea016c02d07de16da016d3cd00061b6c02284d907a207940a2938f087e00b404480512136051c07b402d800607940a283e711ba04746a6802d0495047608e800303ca05142c388dd0766050c2989736823b16dc02283ef07ce10fc0cf88dd0c76144437d97a70b024dac08e88d70066466ca9d419f8a26067c2c093cd0c7e05ea0cfc0450c76131426484c70996067c37e862f0da205ea0cfc4c50992067c298817a833f0114263863b09963e3431980e31e020c420bdc5810ac9056e1f789bf240d051e46e863b07da4d348bf81af15cd01160e381e50c7601140a3863d06362dea0a3c63b008a051c18d817a828f0c6c65f4045aefa051c88680450c7a008c18a938f1ae6193c1c288dd02b61a9c5d1831506de067c82b893b2151067e2c9950517ba39b42c0812882b718f401183151ae6193c1c2932517460dbc856404580460c549c78d730c9e0e145d09325062a09845f7863b06de01120a3c15b032a071c01181e5028e2e84b5a8bef00de2d1c55d414780461b6c31e867317464e3cb5a806f1786051c55e41958c76071c8ae86f903172dec0bdc1e50c7a2de20adc63b1bbe5b1403f9146813f1724086809f131900d621d803482a3138c01a41458c9600d209dc54d042104ce0a28ac8822b15d40a8410180460a2a000c571000103e636d81c481e30e9c1f940b7826645dcb6140a981520dac35b86c104bd02ce007815280e302dc07880f70af604040bd80710e4203e400a811506aa02ca07cc513001e462464d405586de1f9402a838e816f05ec9c78005001e03c400a809b01ee016402680b7008d03c60bd813b11b201c4434813a80e30674001807102f604ec38e80f10a2618f49cb83d1294e065441d8593108a4d2c22f8f9d002501c60bd813b11b2062c0bd938f006a0674001864102b615bc2898ae90026057c07c840700e204644a284290769062e0bd938f006a06742b78123080e2ba407cc15f0d2e194c6ef90cc81e303c42bd80f882b705ec0ad88bc816702cc2bd809c82b704ec0bd867f2732062c1bf8153271e056a0c5c18b02f703dc2bc801c8277070400986870276041c9c78005001e067c0bd95a7037202ea0e0c0f10aea03120dcc5750041067e002819e835b114c215803480234ab4008400380062fd2006c0030019067e0018286833b000c5fd401f8006007a0cdc00315ad06660018a728303000c217417f8006126a0adc00302b505ee00194f282df000c3a2407d800601f20b2c003188d057e0018de682a7000c63d413b800653ba09bc00312ed049e00189f08247000c6e4411b800632d208cc0031a1904560018ca68203000c6be40f98006365207bc003158503ce0018b4081e3000c5a840e980062fb206cc003127d031e0018938818b000c6ec40bb800632f2059c00319f9029e0018d20814b000c4c4409d80062c0a04dc003172902260018bc880e3000c628405980062f8a028c00316d501360018ba8808f000c5c0402780062cda010c00315e100760018bd68027000c5ff4011840e00d2001c01d00062e3cb5a800315760044009938f178215cc3708d8b2ee9007600885b10006041c010892515762e3c5e78027003a0d6c1ae813717422d8c5ed9109035a03a41d29588804f000c5e080110dc21c2443d883510f21d4400985b103ca362c02c84e11e5613cc1ae95190b26165c5d08b6317de2f6c06282450df610542c2917b0a32091c3da855b058e3df2010c003003a0d7c5c7401d802216c4083831313750046008935903ca000c3708ba110e243b45c7836b193100460018be5002a004c00180110086249455d801d17b643ac439881b1eb22f3c9c7831f07660c24062401d80061b840218abb002602045e783130af25dd45c74011802201c400981e500062d8c645919510e621d400e80c71575007600186d906ca0ea44468bc1271e2f3a008c0130e0600449c7828b1642000c5b18abb25a240c2008c07100062f6c0f2919510e6206c39e801500062f3c7ac8abb042619845f840038022144c192801d0cf20044001870302a60674439883d0042004c17c8027013609042fa93a90bf617741e89397008e4ef410d80a70caa3f72023c011003a19e40a9819d10e620f400980270006026c12085fb07a23522013c58f269a47dcb5e4021802234b400e867902a60674439883d0006031412085bf0bea17749d4815300422d244d08d1c80430be49de401d804219cc3248011000600740138047013606741208873107a17d42df85dd1bee26b437e82f927ea2a3a013d6b5002100861eb919510e620f40018011003a364c07685bf07a2090408a809a80230c9400180512cb2007400181531b160674439883d009a014400880890bea090404d87030042206c17c976d2bfe357c14c81310a52141c7768cfb004e33da044c021000617845e24051809a067443890ed10e646ec43a80030db2362c00886e100422f14028882906b634cc9c8834b2f1d01460a9819d10e6) (q (ReplayFast.packedGroup 6 0x4a24007800506fe005cbbb812b288e020c04290812e4e00ac37b8019019e03340c883110daa065c78d80131cb63a9455440139472169c3a68cd7026a0422008c1ff16ed00360d8821a80171604b6495630a6d0026000802304365cc400481a51bda32142eb8b571552324c5ad800b271e054464592908017000401185d71bda290c99781351622160c0a6851900c619cc3e5936522d900260008ded00460b6433b9543155e175c2ba8f7902ba0544357820d0ca22e8c031959f1749000e18482a68003002400196b500010026004801100024e3c015800b0b6e1974043906e80130024000938f00190046000938f005639940a490ef002e0c32006c00f06fd000e00680f7013600240cc817f00061b6c03887230fda0282006c0090099002e059800980120d04000800b0a2a548c0e380fa801700241a080012d7a5a9c002938f099d00260008005271e05fc00480030db60054b5a801300e2002c0628b8d01e65c2405d400b80e2004c000802b0042002c09181192e12046a005c0710026045400696a5014d00260008005271e04042c380130016002413d83b30062144c024803e80131cf4000802b2b5a000c46e8127014a0d4409b80090305002e0028587271e56ca004c5e10db620f4ad5807301d9000600181e500261a1c04d8009000201441ae8c8680130024083807d000a14ac0384001800600940048005000203a496d801080030074000808907b600940f2807d09c2002c00a852f016e207c40d851901ee20344188585108e3544795400b803a000404483db03ca1384bcf819d004a002c023807d0012001404d8375002a1bec20a813501ee009c28c85850b2602aa012c001011201f40f2800900b2000c017802501d213840b18012805f0074284800b008e0004044807d1ed2002404c83211032208487688830336026c021972b01d1002e00e800101120024b5180032d4e04c41208e4b002500067b4805f08be002c0d3858300ce02040498001006600bc28f9736806700cc812852111090006005858300be117c03880990482000c000879307a20192000c0030482020405680930012002c0d380670cfe243c0098071000a079404c84d909de334c04d81c701ee00743c5803b06be03a40238001068203ac02c94ad201d02062c1805f08be002400581a700e219fc04c9675264209041e8800300cb066c03240678cfe091c20b405f83ca002c038805f00261a1c04d835f27ae000a01dc1e501320d7c1ba803a80bf03dc005c67f0012001488480b50b22002c0d5809506e6230a013c5b90d7e4e7a010c021004e5ee404e401f9b125f4472c400b93920e941d1974b06120202000c6dd110620847ac80008013007400480f7009a026461c87e5003e0d8c005838e80130134004835b0135002602f807d009a017c0f28009013200740448015001e1b744058883112a208404d80d72bd207fc0ce80e900060f6c8aa92db00b1017e04d81e50012004c02f80c70006071c0d0405f8026003c00180d30cfe02d40d0895f0c7604b402f92270ba6090427a8067134e0f4422f8e9281a7004c063c16f009a014434380a88013026c004804c80771bb477a8687002500260238009007601f60448577003900ee17a835b06fe054c04c8015069237c440591e50f9e07c400386ed1eee241a004c37f02a6026401d800900fa0ba4141400986b6026413c80031ed21bb40f2827d00123bd4ad187cf0fbe1a1c11f403b86fe054c08380c70cfe257c1a4803b071619742db906e818f01f40f2835b0b42004a000c749000102aeb5d856681435edc00a409983ca19ac009408d8436068a040c4bd054d01e62b5953f0acd01de28c85a30aa61592032c3cf0025012e7eb8e29120e05f43d98f06805700ac04080048093047cb6d8d47272500ae024802b1b2d0126040806500561bdc02580ab0a2201dc1de8049256101de03292f70e4e195c8ee406580561bdc02580ab0a220484100841b00ca4bdc393929923ba0c1443b406580561bdc02580ab083614440908143029614cc8cb80950132034ca0e8555250e457403c8f60809716049b5404981c21eccb37404591ee2bbc019402b8dfe0194288802b0296011495e96a3000601948c085110dfe00ac0a580450302144403286ff0056003c0a58143008a4e3c0b2801301b23bb40ce86db230201c4435884500a2456404d4045a57a5e6a015c6ff00ca144417c802b26e100fe289898d0ad64e5c2d294ae8023004494581c70caa0674009815f008a011c0288077013500460bf8003038e004402181e5018e01c413c86db033a0e240cd803e8023071c32a817f033a000c2ef86db0e7a079406e808900a20124863976f07a200742c38e71272e4bdc28a804b0021012641d883d106e43b442e83a927ce1ac413480f6808b5a8c04683412ef20de4846932525760282012c023008a00740118025002a04d407b40258a1e04c4109873d004a0ebcb3295b70426162c0df95df1eca012400a8e050b460492012d6652b6e040c39e858b0426297c0df81e900862594075802509ea4f7c9c180190b4605d407e4025a0d6008c012404582620d4c2c38131000a2cf49c783b32b6500b6016811d29a6011408e91812dcd011608e81470b1e011446e8141005a051c31d80450dea18bcab58634828f011401686f50c761b4428896e70c5e) (ReplayFast.packedGroup 6 0x24c052804f000a019c06280db036e03fc170805d041607940a8816b0202415a06dc00f0b22070c0aa83050276501a062c077014a044c0aa8563049901de0018095021a031426394032812184401d8057009e01da062c003012a44740528027007607d2013c003012a015a001c00f004e029405b80b30e4a026408f80c5036e000a062c03b014a02dc0598133004e06a412d811f0132036c06080cd0e4a1a7461686312eda0c4426081b305b5009e05280b70166009c006c02b019a57cc9be800d1319030605980990e4e051a037c0c50acd009e03780a5016e02cc01d8027020e030402186ed003a02940f893a3274202842c9841503e9030605280b7016600ec08381f1018200be5ae8b75005e2ca495440c1814a02dc059803b020e07c46b080c118ba1b74b2e91e481831b740b1839301ca1f92037c0a5016e02cc099810b007601bc08381f1179a1b740b8817502de030405280b701660aa495440c198ae0304a89836f29ce1a8c82c417586c22d820b8c0a5016e02cc045416f9976302c33b8c5e806b027c0b18b5c804f00ec05280b7016600d4a0481cb0996131c0138632806b029405b9081012602cc01a805103ca05ae0a88126806b389c82f803520c905a61f981e5136e4f82048c0950c2e02440c7416596ca02240b1c2d903c901a61f9806901e1057e09c8597024d057605985d482a710f40ef8110829b160401588a6828f4a5c076406fa35601ba095c09f16ea2e2409596fc828302d40074017814e005a09fc4d300631604015842525722a9a010c02100610236010808c818300840d240018182000209cc021029904de010940c82670084b2f412d83ba0002095c021265d049e0109544824b00840e941138042044a091c0211485047e0108814823b0084524411b80420df208cc7b9000100f6010803c822b008458f410f8042491a084c02112bd01a601080688207008472f41018042296207ec021096103ee010886c81ef00843e940f3804237f2076c0210f4503ae0108c7481d3008464440e7804228e2071c0212e65036e010971881b3008497340d3a2ba0002067d6c500010336010922c81970084b0740c78042169a062c0211f45030e8cc8000817f547c00040bba3ba000205cd29b000102de3888000816b1c3c00040b38e720002056c70d000102ae3858000814f1bdc00040a58dea0002050c0211739027e0108b9a813b0084557409b80420dfa04cc02104350256328800081270084174408b80422e7a044c0211745021e0108b56810b00845c140838612003a040c0212e6101fe00096c517c901f600096c5031901ce5ec841517cd018e010806280e3006455a400d80420032037c021261501ae010803b06fd0146010803b06fe0142033c021007600140284065894206ea02fc0010b02144c29a83e700564a6c0ee83c5269501660158057802e003a028d24d2149012e010837f00950136010800507e6012e9269090808f0004007802b271e01fa01fc03b007e0084021802b00164e3c02380490db62e8c5cc81e51b1615ec0878b82809300845d0404780024664010821b00562e7403797311205010e0108b6e807f00fc02186db16f1010e02180470091010e9c78042809300041b1938f0092032c5714049803a4792021c0b918da328201fc03f06c6010c8c3804783ee01ba021d37d026200842c9938f131a061402180471afe2a3458680db2962532a023c0210db63cc45df86792e621132021c0010042160439c92a7013e175201fd4770b2626349be81850262030a00cc0211736006401d803f179a5f045ba403f80762dd40108001179e1b6c5cd836f003214fc1b1800f002e00540fb83cb230e47942c993191879006600c810700722f2a01dc0010686003a00cc019179d00ce0a884dc803300840008b9b0db600cc5e68019068600545ba81f70796113201cc001004249c2019c02100022e6c0fd86db001e0d0c0198caf00721132019c021173607ec36d8673006500e68618db0806711345ba402f96ba19ec5e74027800209843ca86d12769008e51987371469003e00080230df20be4007803f0e2e194401d979b004e00540198039048241b48d1833b005e006494c97190e4e45d401881ff1fb2597c4509315007a14642b389670c4500fe000802305f200ecbcd917500ae04fc00786f914a2201c328916f068a078c28f8a448077000401180e7007e0004011802f00760a84392895f1112085201fc023040600ee0008023005605c2019c001004600e400c8be5004e5e6c12096a901ce2f9a018cba32d522e82011c0310046009c00c801506fe0004ac0830f0115008e00080232b02360a018c02720d9008e00085fd0062009c011803f0002008c0138019007600cc2fe802720da000401883c500461df41c2842503ce0f1c2b6403f8d3e1df4836403b817e41b2019c0310bfa0984838403180420dfc0184005800a0dfa018c0210032037cb2f8015004e04e402540278002008c013402fa31a0002013c001249a039c000924d05f20d9c37c8339066e0004a0b800f00320854015929902d205acbcd87250e4e23fca09822d28163fecaa880e300ae45bc035813305461a640da9286803b00849264019803a008400c924c803b008400e4025a122426416b8e368043008c000401d80320dfc8364019abae0002009c9f90002)))) (q (q (ReplayFast.packedGroup 6 0x4071401b801e00240988e05007601ac00e8189001f079401d8009026200a401682d90056006c8fc9279224a026c00e802f00a21abc763902320120724112800e805f00ec004813124f2026c00991f905aa00a4001844701b215647368075027200f414f401b8056079401682d5000600ec004806d0d4e1abc028810d003600bc1b7818a8037237401d8d431cce395c0bc801a805f00acafd8008805700ec015402d800607c40f2803b003a0e443f190ed252a055c5bd402b818202ec6ff4029800600ec02e8ed90621007e0058009007607945948bcf001619cc04f8b7506de026c5c4801f049e061c5e580cf020d007e0be80071c6d006e7a086a71ee9005eb5781772745003e02091190145002600581e50076026c004800f01a6041c00e90ab028a2f940248b8f06b600ca004c01b0012046406780010076026c0f2801f1e1e42acb6481951e76005a00fc00b018e03a40758afd01ed006e005801b013e022c083803b01360794021801d010a1bb49ce82f50142012478790ab010618f480380890be217bc00f85070d91006e01d801b171a040400481e5005200ec005835b179a041c5bb891d17b20bd403d93a710360152014c00b179a1b741ad8107007614fc05d872516ee01fc17a81110ce601cc5f38a3f15ce007a00dc00b020e07940ff801b001600a41ad96350fca09f45e7402980162e2200dc1ff0052496c00d402983fe00ec0f280bb0e4e00a428c800d0b263d54417883921da1fb47c493e72c6a31da00dc00b020e00ec04d81e501fa1b740ff8b8b06b6035c8f086ab17ba000c7f140119fc23c3c00387b324e900260f2801b0076024c00480cf018600448328195002e056478296c91e81005e067807d0c7a2f6a008c01b0012030c031816501ba18f434b90da8013002c049803b0036041c008809f002e049c004802b0142057c284817300a61aa48b1402b8016040c04f810700763c9404190130056141c96a8285010d00ae09081650d2e037486d40098016004404f801b0126005c0938063007618f409e8165027202ec28c80090e4e00aa00bc0490016027c01d808b20ca18f409e80890142029420a8f050a323f22008c00b020e00ec01686dd005e19cc00b82d906c25434a738010802f00ec016802f0ce61b745a9836f002d00be36e806316c6002c083867706c2539c032950c805b002c083803b179a07fc017402b824203b472c402980063be428c81208037002c007803b01a600745948c8b020e04ac00b8eef009202141ae83fc802f002c083808700ce2d82006c0a70b86159a005c03b001616c4006801d0056002c2d8801726fa5b24400809b002a16042898535259e49d200bc0590b02002c04d801b2a4e00c400b401b8036002c015859701f9006e04d90a901ce002c015937d2d923fcc7b881ff2d6a049200bc02d2a4d002e00e802b00ae00ac00580a1003602e49c78bdd0072005c0148b8d1b6e32cc6bb835b0db619e437680dd1dea144c0a981d4802f00ac00b8bd88073160404d802d0063144c16f400b8136006c015800b006201642c080392d9214f429b844b017d00e69c7802b005a11148238e6c805b160400d80b70d9a14d401690aa8063026c0158031005a42ac22580568063161c04d803102ba00e400d802b1ce24e5cb6486cd016e00fc2289275002900feb3f80248073006c01596e7025a14549cb4031800617240a68e6d098e00c200bc0030b0e006c2e8813f2d6a005c07d8105031d002e00580172205002e014809b0056015c005803910025ad49be90df007e49d45014039803600ac02b800b0136017c7364029adba006e02c87270282006c014853d08b206b40a592c6805300ac059814100b24e3c00d8077009e0fbc1f3937d005200e40a18531008a1b5a03bd047100252ca022c5eb11ae44e40648501296500a6014937d0292005c04980b3269602049e68076805301643938725021200a41f780450352472a022c05907ce0fbc097938f009e1c9404181430a620112014c01b00b21c9c0a087250a7a1164041802880ef1a5c0a08160803701640a08727003600c4263845d005600ec070812901a202cc066912300f1006e02c938f028202cc209801b0192035473281370a021a74046401b8e4e013c00d829300ee0bec3fc40798136005400e927480ef01643938a572486056a00dc05908224e3c01d87270282013c392812f0526006c05886ac8037006c1228647046a0baa033cd61073901960ff8cb680a707943438b7c807b025c00191d105961a8401e80ef264a03cc059805280470124ad48b8e802f008c9be400f802e003a01bc037001d0186047800e80bb08dc007405b815a003a027c0ab001d011e181800e80730c14007402380b20f9c298938f0b024c5403c40038006025402c8022804f00ec002402380060254840807700460fcc0488169001e000c04a908100460fcc0488027218201dc0c7861f204e0aec85c8e3f01ea018425b85fd05aa024c88b8137023626a49f58279212208aca5b90b70cbe016c1bb91fc804f000c04a89b70047000c04a802300ae00e404c4023801e011c0018095004e0e5c01d928f016a0194884839f0126420431d80a5006e015c002910706220b8433496b70b260074b128ea50246008a013c03b001e000c04a908100ee063c01384190836184469d80b52212) (q (ReplayFast.packedGroup 4 0x9c2007c6570001003613790ac8013002c004800d06de00540078193003207dc1b185790dba0c4c8f2400f802a002418a809b001a0dbc37681e50002003c00b801b01ba4a54b54889700462e3c3e881f1000e0bd4057401b86de0254376863b17de5bfc5fb40178016000400980570cae080400180f124ea401c012804708364ada007c36f0dda18ec55d96ff157d0036004831503ca0004006809d0196026c00580210006025402b811d040203c4848400d8016027c2bc80150dba1bb402d80cb010a0d7c17a800d0e4647c467687550b26028418e8519029e1552006c673009100260f2800d00121c8401d804316a62db402980a916f900360058001028200242b7803b16ea15dc88f8b7280130794000803b16f200ec021800906b62db2004c00b16ea18ec07c913716f6025408b4001802a00ec04d800b0002002400f813500760274021801d0dda003c7be801b020e022c00b80a10b0a14647a881772742164c006401b807600a2007c0010076002400f800f003600a606781151ea1006e0058135013a04c4083808b002e02842c2851900dd003e004801f026a000404e8131005600a2000c03b003a002400f813503ca003c01d801b1efa053c0988001005316140df400180762aac55686ed05ea0c743aa87d1113a1f9c94a9635157a) (ReplayFast.packedGroup 3 0x5e3418005012600ec004824103e200f48d68ea5010e2d4c5aa86ed2b5100460028093002a00ec004824103ca000404d801d2c4a47e4009973d000e112404a8051002242b4188803b003a026c17d826714f227fc75280872b522d52008c6a920ad00160008005012a09bc34b800f807601ac00e90ac800b0004009803b000a007400a800f000649d402b805b0022185c3079249017a05b2008c00b002600ec002801d002a003c001927500ae002412081e5002e42b471b8fe10d0e05f45f880111e1e045c087816707d2013200bc00b0002015c01d800f0402007400281e50012090431d8071179e2f4c0d080690d0e))) (q (ReplayFast.packedGroup 2 0x1ac01d801d000a024c82b8015001200343d980e101be1a7c0b280dd001d003671b87811fc10026001803b0012090403092970621000e01d801d002a0004035800d000602540099274801b0044035800c802300ec0008011004e350c16880950d3d00460088019002a005c93a40198002004c86f809523a1) (q (ReplayFast.packedGroup 1 0x48fc800721e6476c72d81bd1f9a3d5c04e4001801600ec035801d000a024c00a800100b600240069057006a003c04a8063006e045c025400f8006) (ReplayFast.packedGroup 0 0x3ca00ec00a80050126000c7be806b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33492 : (runProg 6 (evenMask 217) (s33492,get4 s33492 0) p33492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h90 h93 h94 h108 h109 h114 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,(R (R Z7518 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z779,(R Z4742 u76 76),Z779,Z779⟩,⟨Z1768,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1768,Z1768⟩,⟨Z2620,(R (R Z6727 u44 44) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R Z190 u84 84),Z3868,(R Z7757 u28 28),(R Z190 u84 84)⟩,⟨Z1081,(R Z4863 u76 76),Z1081,Z1081⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z6922 u28 28),(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4137 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z4976 u93 93) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),(R (R Z5545 u93 93) u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3069 u127 127),(R (R Z7103 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4387 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5100 u20 20) u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5734 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7601 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1815,(R (R Z5232 u93 93) u120 120),Z1815,Z1815⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z269,Z3923,Z7782,Z269⟩,⟨(R Z1124 u94 94),(R (R Z4895 u76 76) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,(R Z5458 u114 114),Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),Z6969,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4164 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),Z5005,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5584 u93 93) u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 Z3193 62),Z7165,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z665,Z4516,Z665,Z665⟩,⟨Z1649,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1649,Z1649⟩,⟨(R Z2423 u45 45),(R Z5771 u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3469,(R Z7357 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7654,(R u1 Z41 1)⟩,⟨Z864,(R Z4808 u76 76),Z864,Z864⟩,⟨Z1847,(R Z5262 u114 114),Z1847,Z1847⟩,⟨Z2669,Z6861,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3996 u76 76) u93 93),(R (R Z7814 u44 44) u108 108),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z5495 u114 114) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4194,Z473,Z473⟩,⟨(R u90 Z1421 90),Z5040,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3318,(R (R Z7244 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z702 u94 94),(R Z4576 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5805 u114 114),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3527,(R (R Z7393 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,Z7724,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z4838 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1893 u45 45),(R Z5301 u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2740 u61 61),Z6896,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z4954,Z1206,Z1206⟩,⟨Z2044,(R Z5519 u93 93),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7035,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z518,Z4324,Z518,Z518⟩,⟨(R u62 Z1515 62),(R (R Z5066 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2336 109),(R (R Z5694 u114 114) u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4682 u114 114) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z7457 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7537,(R u1 Z12 1)⟩,⟨Z787,(R (R Z4747 u76 76) u117 117),Z787,Z787⟩,⟨Z1782,Z5212,Z1782,Z1782⟩,⟨Z2633,Z6752,Z2633,Z2633⟩⟩,⟨⟨Z194,Z3876,(R (R (R Z7764 u28 28) u44 44) u108 108),Z194⟩,⟨Z1093,(R (R Z4870 u76 76) u114 114),Z1093,Z1093⟩,⟨Z1952,Z5438,Z1952,Z1952⟩,⟨(R u63 Z2830 63),(R (R Z6928 u44 44) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4142 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),Z4981,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2086 57),(R Z5549 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4416 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1606,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1606,Z1606⟩,⟨(R u126 Z2388 126),(R (R Z5739 u114 114) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7325,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R (R Z7614 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1819,Z5238,Z1819,Z1819⟩,⟨Z2657,(R Z6839 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z287,Z3967,(R (R Z7791 u44 44) u108 108),Z287⟩,⟨Z1129,(R (R Z4904 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1974,(R Z5467 u114 114),Z1974,Z1974⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4171 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5010,Z1372,Z1372⟩,⟨(R Z2159 u44 44),(R Z5594 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3207 126),Z7176,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,(R Z4530 u114 114),Z675,Z675⟩,⟨(R Z1653 u94 94),(R (R Z5125 u20 20) u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2434,(R (R Z5776 u114 114) u120 120),Z2434,Z2434⟩,⟨Z3489,Z7365,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R (R Z7669 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4815 u76 76) u93 93),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1854,Z5268,Z1854,Z1854⟩,⟨Z2677,Z6867,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z318 71),(R Z4014 u76 76),(R (R Z7827 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z4924,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5500 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7008,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z485 90),Z4203,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5047 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2226,(R Z5659 u117 117),Z2226,Z2226⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4598 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R Z5146 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z5814 u120 120),Z2489,Z2489⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,Z7730,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4843 u76 76) u114 114),Z1044,Z1044⟩,⟨(R u109 Z1908 109),(R Z5418 u93 93),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2772,Z6905,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R Z4108 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4960 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2054,(R Z5525 u93 93),Z2054,Z2054⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7053,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨Z1554,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1554,Z1554⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5703 u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3376,Z7278,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4710 u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z5866 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z7467,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R (R Z7561 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z799,(R (R (R Z4753 u20 20) u76 76) u84 84),Z799,Z799⟩,⟨Z1794,(R Z5223 u93 93),Z1794,Z1794⟩,⟨Z2642,Z6764,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R (R Z7772 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z4885 u76 76) u117 117),Z1108,Z1108⟩,⟨Z1956,Z5444,Z1956,Z1956⟩,⟨Z2837,(R (R Z6942 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4147 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4987 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7146,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4443,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5744 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z7334,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7634,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4778 u76 76) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5243 u117 117),Z1825,Z1825⟩,⟨Z2661,(R Z6845 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z291,(R (R (R Z3979 u20 20) u76 76) u84 84),Z7798,Z291⟩,⟨(R u7 Z1139 7),(R (R Z4909 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2899 u64 64),Z6983,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4177 u20 20) u84 84) u120 120),Z440,Z440⟩,⟨Z1376,(R Z5018 u120 120),Z1376,Z1376⟩,⟨Z2171,Z5601,Z2171,Z2171⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7195,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,(R Z4542 u120 120),Z679,Z679⟩,⟨(R Z1658 u94 94),(R (R Z5131 u20 20) u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2454,(R (R Z5783 u117 117) u120 120),Z2454,Z2454⟩,⟨Z3501,(R (R Z7373 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z4824 u76 76) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1863,Z5283,Z1863,Z1863⟩,⟨Z2700,Z6876,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4036 u76 76) u117 117),(R (R Z7843 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z4930,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R Z5510 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7019,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4219,Z496,Z496⟩,⟨Z1464,(R Z5054 u120 120),Z1464,Z1464⟩,⟨(R Z2236 u108 108),(R Z5666 u114 114),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R (R Z7261 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R Z4610 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5152 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2501 u108 108),(R Z5843 u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3575,(R (R Z7440 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7740 u28 28),Z141⟩,⟨(R Z1072 u117 117),(R Z4849 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1926,(R Z5422 u93 93),Z1926,Z1926⟩,⟨(R u62 Z2781 62),Z6911,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4124 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4964,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,(R Z5530 u93 93),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R (R Z7064 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4358 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1563 63),(R (R Z5090 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2360 62),(R Z5713 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z7287 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4724 u120 120),Z758,Z758⟩,⟨Z1756,(R (R (R (R Z5179 u20 20) u84 84) u114 114) u117 117),Z1756,Z1756⟩,⟨Z2576,(R Z6533 u28 28),Z2576,Z2576⟩,⟨Z3632,Z7482,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z806 u76 76),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1805,(R Z5228 u93 93),Z1805,Z1805⟩,⟨Z2646,Z6794,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R (R Z7778 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R (R Z4890 u76 76) u114 114) u117 117),Z1115,Z1115⟩,⟨Z1962,(R Z5451 u120 120),Z1962,Z1962⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4154 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1362 u28 28),(R Z4998 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7154 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z656,(R Z4458 u120 120),Z656,Z656⟩,⟨Z1639,(R (R Z5116 u20 20) u84 84),Z1639,Z1639⟩,⟨Z2408,(R Z5758 u120 120),Z2408,Z2408⟩,⟨Z3452,Z7346,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R Z4799 u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z5252 u114 114),Z1834,Z1834⟩,⟨Z2665,Z6856,Z2665,Z2665⟩⟩,⟨⟨Z295,(R Z3984 u76 76),(R (R Z7808 u44 44) u108 108),Z295⟩,⟨(R u7 Z1146 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5490 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),(R Z6995 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z462,(R (R Z4181 u20 20) u84 84),Z462,Z462⟩,⟨Z1390,(R Z5036 u114 114),Z1390,Z1390⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5614 u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3302 126),Z7213,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z691,Z4555,Z691,Z691⟩,⟨(R u1 Z1668 1),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5799 u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3519,Z7383,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7703,(R u65 Z70 65)⟩,⟨Z961,(R Z4833 u76 76),Z961,Z961⟩,⟨(R Z1868 u108 108),Z5296,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6889,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4050 u20 20) u84 84),(R (R Z7849 u44 44) u108 108),(R u71 Z327 71)⟩,⟨Z1197,(R Z4934 u120 120),Z1197,Z1197⟩,⟨Z2030,(R (R Z5515 u93 93) u114 114),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7027 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z503,Z4248,Z503,Z503⟩,⟨(R Z1472 u61 61),(R (R Z5061 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2240 u108 108),Z5678,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4660 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R (R Z5158 u20 20) u84 84),Z1726,Z1726⟩,⟨(R Z2505 u108 108),(R Z5850 u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3593,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3862,(R (R (R Z7750 u28 28) u44 44) u108 108),Z163⟩,⟨Z1076,(R (R Z4855 u76 76) u117 117),Z1076,Z1076⟩,⟨Z1936,(R (R Z5427 u93 93) u117 117),Z1936,Z1936⟩,⟨(R u62 Z2789 62),Z6918,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4133 u20 20) u84 84) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4969 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2074,(R (R Z5538 u93 93) u117 117),Z2074,Z2074⟩,⟨(R u121 Z3048 121),(R (R Z7078 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4371 u93 93),Z548,Z548⟩,⟨Z1584,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1584,Z1584⟩,⟨(R u62 Z2367 62),(R Z5719 u114 114),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩,⟨⟨Z771,(R (R Z4737 u76 76) u93 93),Z771,Z771⟩,⟨(R Z1762 u114 114),(R (R (R Z5184 u20 20) u84 84) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2585,(R (R Z6673 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3644,Z7503,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7520,(R u1 Z5 1)⟩,⟨Z780,(R Z4744 u76 76),Z780,Z780⟩,⟨Z1770,(R Z5208 u93 93),Z1770,Z1770⟩,⟨Z2623,Z6729,Z2623,Z2623⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3873,(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R (R Z4864 u76 76) u117 117),Z1082,Z1082⟩,⟨Z1949,Z5434,Z1949,Z1949⟩,⟨Z2825,Z6923,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4138 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R Z4977 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2081 u120 120),(R Z5546 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4407 u93 93) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5735 u120 120),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z7603,(R u65 Z26 65)⟩,⟨Z811,(R (R (R Z4763 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1816,(R Z5233 u93 93),Z1816,Z1816⟩,⟨Z2652,(R (R Z6814 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3939,(R (R Z7783 u44 44) u108 108),Z270⟩,⟨(R Z1126 u94 94),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,Z5459,Z1971,Z1971⟩,⟨Z2879,(R Z6972 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R Z5006 u114 114),Z1368,Z1368⟩,⟨Z2136,Z5588,Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7167 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z666,Z4519,Z666,Z666⟩,⟨Z1650,(R (R Z5122 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u109 Z2428 109),Z5772,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3470,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R (R Z7656 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4811 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1848,(R Z5264 u117 117),Z1848,Z1848⟩,⟨Z2671,Z6862,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z309 7),(R Z3998 u76 76),(R (R Z7819 u44 44) u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R (R Z5496 u114 114) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7004,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4195,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),(R Z5042 u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2210 u44 44),(R (R Z5639 u114 114) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),(R Z4579 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5143 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,(R Z5807 u117 117),Z2482,Z2482⟩,⟨Z3531,Z7396,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R (R Z7727 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z4839 u76 76),Z1023,Z1023⟩,⟨Z1898,(R Z5304 u120 120),Z1898,Z1898⟩,⟨(R Z2741 u61 61),(R (R Z6897 u44 44) u108 108),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4067 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z4955,Z1210,Z1210⟩,⟨Z2047,(R Z5521 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3020 57),Z7037,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4326,Z519,Z519⟩,⟨(R u62 Z1516 62),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u109 Z2339 109),(R (R Z5695 u114 114) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3372,(R (R Z7274 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4683 u114 114) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1736,(R (R Z5163 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u57 Z2515 57),(R (R Z5858 u114 114) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,Z7459,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R (R Z7542 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z788,(R (R Z4748 u76 76) u120 120),Z788,Z788⟩,⟨Z1787,Z5215,Z1787,Z1787⟩,⟨Z2634,Z6757,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R Z4874 u76 76),Z1100,Z1100⟩,⟨Z1953,(R Z5440 u120 120),Z1953,Z1953⟩,⟨(R u63 Z2833 63),Z6934,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4144 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4982,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2097 57),(R (R Z5555 u93 93) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3104,(R Z7135 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z626,Z4427,Z626,Z626⟩,⟨Z1614,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R (R Z5740 u114 114) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z7329,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R (R Z7623 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4770 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z5240,Z1821,Z1821⟩,⟨Z2658,(R Z6840 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z288,(R Z3974 u76 76),(R (R Z7792 u44 44) u108 108),Z288⟩,⟨(R u7 Z1132 7),(R (R Z4906 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z5468,Z1975,Z1975⟩,⟨Z2890,(R (R Z6978 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5014,Z1373,Z1373⟩,⟨(R Z2160 u44 44),(R Z5595 u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7181,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z676,(R Z4539 u117 117),Z676,Z676⟩,⟨(R Z1654 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u109 Z2438 109),(R Z5777 u114 114),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3491,(R (R Z7366 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R (R Z7674 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z917,(R (R (R Z4820 u76 76) u93 93) u114 114),Z917,Z917⟩,⟨Z1856,(R Z5273 u117 117),Z1856,Z1856⟩,⟨Z2678,Z6869,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z319 71),(R Z4022 u76 76),(R (R Z7828 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z4925,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R (R Z5503 u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R (R Z7012 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4214,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1449,(R Z5048 u120 120),Z1449,Z1449⟩,⟨Z2230,(R Z5660 u120 120),Z2230,Z2230⟩,⟨Z3327,(R Z7255 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),(R Z4599 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5148 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,(R (R Z5839 u114 114) u117 117),Z2490,Z2490⟩,⟨Z3550,Z7431,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R Z7734 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4845 u76 76) u117 117),Z1046,Z1046⟩,⟨(R Z1920 u117 117),(R Z5419 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2774 62),(R Z6907 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4121 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4961,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2055,(R (R Z5526 u93 93) u114 114),Z2055,Z2055⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7055,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z538,Z4335,Z538,Z538⟩,⟨(R u63 Z1557 63),(R (R Z5071 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5705 u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3378,Z7281,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4711 u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R (R Z5869 u117 117) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R (R Z7470 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7562 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z800,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z800,Z800⟩,⟨Z1797,(R Z5224 u93 93),Z1797,Z1797⟩,⟨Z2643,(R (R Z6775 u44 44) u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7774,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R (R Z4886 u76 76) u120 120),Z1109,Z1109⟩,⟨Z1957,Z5447,Z1957,Z1957⟩,⟨(R u63 Z2840 63),Z6950,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4150 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4988 u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5569 u93 93) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3119 u122 122),Z7147,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z652,(R Z4447 u114 114),Z652,Z652⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,(R (R Z5747 u117 117) u120 120),Z2401,Z2401⟩,⟨Z3446,Z7338,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R (R Z7639 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4780 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z5244 u120 120),Z1828,Z1828⟩,⟨Z2662,(R Z6846 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z292,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7799 u44 44) u108 108),Z292⟩,⟨(R u7 Z1141 7),(R (R Z4910 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5474,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2900 u64 64),Z6987,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z444,(R (R (R Z4178 u20 20) u84 84) u120 120),Z444,Z444⟩,⟨Z1377,Z5019,Z1377,Z1377⟩,⟨Z2180,(R Z5605 u120 120),Z2180,Z2180⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7198 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,(R Z4543 u120 120),Z680,Z680⟩,⟨Z1659,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1659,Z1659⟩,⟨Z2456,(R Z5784 u117 117),Z2456,Z2456⟩,⟨Z3503,Z7377,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z7697,(R u65 Z67 65)⟩,⟨Z943,(R Z4826 u76 76),Z943,Z943⟩,⟨(R Z1865 u108 108),(R Z5292 u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6878 u44 44) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4038 u76 76) u120 120),(R (R Z7844 u44 44) u108 108),(R u71 Z324 71)⟩,⟨Z1177,(R Z4931 u114 114),Z1177,Z1177⟩,⟨(R u71 Z2021 71),(R Z5511 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,Z4227,Z497,Z497⟩,⟨(R Z1469 u61 61),(R (R Z5058 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2237 u108 108),(R Z5668 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,Z7263,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z4611 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1720,Z1720⟩,⟨(R Z2502 u108 108),(R Z5844 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3579,Z7442,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3859,(R Z7743 u28 28),Z156⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4852 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1928,(R Z5424 u93 93),Z1928,Z1928⟩,⟨(R u62 Z2783 62),Z6912,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4130 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z4966 u93 93),Z1235,Z1235⟩,⟨Z2061,(R Z5532 u93 93),Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z7070,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4359 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1565,(R (R Z5091 u20 20) u84 84),Z1565,Z1565⟩,⟨(R u62 Z2362 62),(R Z5714 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R Z7288 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z764,(R (R (R Z4733 u20 20) u76 76) u84 84),Z764,Z764⟩,⟨(R Z1759 u114 114),(R (R (R (R Z5180 u20 20) u84 84) u114 114) u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2581,(R Z6557 u28 28),Z2581,Z2581⟩,⟨Z3635,(R (R Z7483 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1808,(R (R Z5229 u93 93) u114 114),Z1808,Z1808⟩,⟨Z2647,(R (R Z6802 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3885,Z7779,Z247⟩,⟨Z1118,(R (R (R Z4891 u76 76) u114 114) u120 120),Z1118,Z1118⟩,⟨Z1963,Z5452,Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),Z6962,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4156 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R Z4999 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),(R (R Z5575 u93 93) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3189 62),Z7156,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z657,(R Z4459 u120 120),Z657,Z657⟩,⟨Z1640,(R (R Z5117 u20 20) u84 84),Z1640,Z1640⟩,⟨(R u63 Z2409 63),Z5759,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3455,Z7348,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R Z7650 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4800 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R Z5254 u117 117),Z1837,Z1837⟩,⟨Z2666,Z6857,Z2666,Z2666⟩⟩,⟨⟨Z296,(R Z3990 u76 76),Z7810,Z296⟩,⟨(R u7 Z1148 7),(R (R (R Z4915 u20 20) u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z5491 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2937 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4182 u20 20) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1391,Z5037,Z1391,Z1391⟩,⟨(R Z2187 u122 122),(R Z5632 u114 114),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3303 126),(R Z7217 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z693,Z4564,Z693,Z693⟩,⟨(R u1 Z1672 1),(R (R Z5136 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5800,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3521,(R (R Z7384 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R (R Z7708 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z4834 u76 76) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5298 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6892,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4051 u20 20) u84 84),(R (R Z7851 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1202,Z4935,Z1202,Z1202⟩,⟨Z2036,(R Z5516 u93 93),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7029,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z512,(R Z4315 u93 93),Z512,Z512⟩,⟨(R u62 Z1504 62),(R (R Z5062 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2241,(R Z5689 u117 117),Z2241,Z2241⟩,⟨Z3352,(R (R Z7268 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R Z4663 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R (R (R Z5159 u20 20) u84 84) u114 114),Z1729,Z1729⟩,⟨(R Z2506 u108 108),(R (R Z5853 u114 114) u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3594,(R Z7450 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,(R Z7752 u28 28),(R Z164 u20 20)⟩,⟨Z1077,(R (R Z4856 u76 76) u120 120),Z1077,Z1077⟩,⟨Z1937,(R Z5429 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z6919,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4973 u93 93) u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2077 u120 120),(R (R Z5539 u93 93) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3058 121),Z7080,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,(R Z4377 u93 93),Z551,Z551⟩,⟨Z1585,(R (R Z5097 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u62 Z2368 62),(R Z5722 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩,⟨⟨Z774,(R Z4738 u76 76),Z774,Z774⟩,⟨(R Z1763 u114 114),(R (R Z5185 u20 20) u84 84),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2586,Z6723,Z2586,Z2586⟩,⟨Z3645,(R (R Z7508 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7531,(R u1 Z6 1)⟩,⟨Z782,(R (R Z4745 u76 76) u114 114),Z782,Z782⟩,⟨Z1771,Z5209,Z1771,Z1771⟩,⟨Z2629,(R (R Z6744 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3874,(R Z7761 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1087,(R (R Z4865 u76 76) u120 120),Z1087,Z1087⟩,⟨Z1950,Z5436,Z1950,Z1950⟩,⟨Z2826,Z6925,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4139 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1317 90),Z4979,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2082 u120 120),(R (R Z5547 u93 93) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7124 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4408 u93 93) u117 117),Z599,Z599⟩,⟨(R Z1604 u127 127),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5736,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7604,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z5236,Z1817,Z1817⟩,⟨Z2655,(R (R Z6825 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z272,Z3947,(R (R Z7787 u44 44) u108 108),Z272⟩,⟨(R Z1127 u94 94),(R (R Z4899 u76 76) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,(R Z5461 u120 120),Z1972,Z1972⟩,⟨Z2884,Z6973,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5008 u117 117),Z1369,Z1369⟩,⟨Z2141,Z5589,Z2141,Z2141⟩,⟨(R u126 Z3201 126),(R (R Z7168 u44 44) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z667,Z4527,Z667,Z667⟩,⟨Z1651,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1651,Z1651⟩,⟨(R u109 Z2429 109),(R Z5774 u114 114),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3471,Z7363,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,Z7657,(R u1 Z44 1)⟩,⟨(R u90 Z895 90),(R (R Z4813 u76 76) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1850,(R Z5265 u120 120),Z1850,Z1850⟩,⟨Z2672,Z6864,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z314 7),(R Z4006 u76 76),(R (R Z7823 u44 44) u108 108),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z4922,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5497 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R (R Z7005 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4197 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1427,(R (R Z5043 u114 114) u117 117),Z1427,Z1427⟩,⟨(R Z2212 u44 44),(R (R Z5640 u114 114) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R Z7248 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z704 u94 94),Z4582,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,(R (R Z5811 u117 117) u120 120),Z2484,Z2484⟩,⟨Z3545,(R (R Z7407 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R (R Z7728 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4840 u76 76),Z1032,Z1032⟩,⟨(R u109 Z1899 109),(R (R Z5307 u117 117) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2743 u61 61),Z6901,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4071,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z4956,Z1222,Z1222⟩,⟨Z2052,(R Z5522 u93 93),Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R (R Z7049 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,Z4328,Z531,Z531⟩,⟨(R u62 Z1520 62),(R (R Z5068 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5696 u114 114),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3373,Z7275,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4684 u114 114) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1739,Z1739⟩,⟨(R u57 Z2518 57),(R (R Z5860 u114 114) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R (R Z7464 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R (R Z7548 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z794,(R Z4749 u76 76),Z794,Z794⟩,⟨Z1788,Z5220,Z1788,Z1788⟩,⟨Z2635,(R (R Z6760 u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7768 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4883 u76 76) u114 114),Z1103,Z1103⟩,⟨Z1954,Z5441,Z1954,Z1954⟩,⟨(R u63 Z2834 63),Z6937,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4145 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4985 u114 114),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2099 57),(R Z5557 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3106,Z7139,Z3106,Z3106⟩⟩,⟨⟨(R u109 Z629 109),Z4434,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5741 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z7332,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7627 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4772 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5241 u114 114),Z1822,Z1822⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z289,(R Z3976 u76 76),(R (R Z7793 u44 44) u108 108),Z289⟩,⟨(R u7 Z1135 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,(R Z5469 u117 117),Z1976,Z1976⟩,⟨Z2891,Z6979,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5015 u114 114),Z1374,Z1374⟩,⟨Z2161,Z5596,Z2161,Z2161⟩,⟨(R u63 Z3229 63),(R (R Z7184 u44 44) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z677,(R Z4540 u117 117),Z677,Z677⟩,⟨(R Z1655 u94 94),(R (R Z5128 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u109 Z2440 109),(R Z5779 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3498,Z7369,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R (R Z7683 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R Z5274 u120 120),Z1857,Z1857⟩,⟨Z2680,(R (R Z6870 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4026 u76 76) u114 114),Z7832,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z4927,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z5506 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7016,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4215,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1458,(R (R Z5051 u117 117) u120 120),Z1458,Z1458⟩,⟨Z2232,Z5661,Z2232,Z2232⟩,⟨Z3328,(R Z7256 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),(R Z4607 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R Z5150 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,(R (R Z5840 u114 114) u120 120),Z2495,Z2495⟩,⟨Z3572,Z7435,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z4846 u76 76) u120 120),Z1049,Z1049⟩,⟨Z1924,(R Z5420 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6909,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4122 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R Z4962 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2056,(R (R Z5528 u93 93) u117 117),Z2056,Z2056⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7056,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4343,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1559,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1559,Z1559⟩,⟨(R (R u109 Z2347 109) u125 125),Z5708,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3380,(R (R Z7283 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4712 u117 117) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R (R Z5176 u20 20) u84 84),Z1751,Z1751⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R Z6333 u44 44) u108 108),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3619,(R (R Z7479 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R (R Z7584 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z804,(R (R (R Z4755 u20 20) u76 76) u84 84),Z804,Z804⟩,⟨Z1799,(R Z5225 u93 93),Z1799,Z1799⟩,⟨Z2644,(R (R Z6789 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,Z7775,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z4887 u76 76),Z1112,Z1112⟩,⟨Z1960,(R Z5448 u114 114),Z1960,Z1960⟩,⟨Z2848,(R (R Z6955 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4151 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z4989,Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5570 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7148 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z653,(R Z4455 u117 117),Z653,Z653⟩,⟨Z1637,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1637,Z1637⟩,⟨Z2406,(R Z5750 u120 120),Z2406,Z2406⟩,⟨Z3447,(R (R Z7339 u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7641,Z35⟩,⟨(R u65 Z849 65),(R (R Z4781 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z5245,Z1830,Z1830⟩,⟨Z2663,Z6848,Z2663,Z2663⟩⟩,⟨⟨Z293,(R Z3982 u76 76),Z7801,Z293⟩,⟨(R u7 Z1143 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5479,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2904 u64 64),(R (R Z6988 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z453,(R (R (R Z4179 u20 20) u84 84) u120 120),Z453,Z453⟩,⟨Z1388,Z5024,Z1388,Z1388⟩,⟨(R (R Z2183 u108 108) u122 122),Z5610,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7200,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4548,Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R Z5133 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,(R Z5786 u120 120),Z2458,Z2458⟩,⟨Z3505,Z7378,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,Z7699,(R u65 Z68 65)⟩,⟨Z954,(R Z4829 u76 76),Z954,Z954⟩,⟨(R Z1866 u108 108),(R Z5294 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6879 u44 44) u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4039 u76 76) u120 120),(R (R Z7845 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R Z5512 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R (R Z7023 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,(R Z4230 u114 114),Z499,Z499⟩,⟨(R Z1470 u61 61),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2238 u108 108),(R Z5669 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1723,Z1723⟩,⟨(R Z2503 u108 108),(R (R Z5847 u117 117) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,Z7443,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R (R (R Z7744 u28 28) u44 44) u108 108),Z159⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4853 u76 76) u114 114),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1929,(R (R Z5425 u93 93) u114 114),Z1929,Z1929⟩,⟨(R u62 Z2786 62),(R (R Z6913 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4131 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4967 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,(R Z5535 u93 93),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z7073,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,Z4362,Z545,Z545⟩,⟨(R u63 Z1566 63),(R (R Z5092 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2364 62),Z5715,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R (R Z7289 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z765,(R Z4734 u76 76),Z765,Z765⟩,⟨Z1760,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1760,Z1760⟩,⟨Z2582,Z6577,Z2582,Z2582⟩,⟨Z3637,(R (R Z7484 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7597,(R u65 Z23 65)⟩,⟨Z808,(R (R (R Z4759 u20 20) u76 76) u84 84),Z808,Z808⟩,⟨Z1813,(R Z5230 u93 93),Z1813,Z1813⟩,⟨Z2648,Z6804,Z2648,Z2648⟩⟩,⟨⟨Z267,Z3886,Z7780,Z267⟩,⟨Z1121,(R (R Z4892 u76 76) u114 114),Z1121,Z1121⟩,⟨Z1966,Z5454,Z1966,Z1966⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6965,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4161 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5000,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),(R (R Z5577 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3191 62),Z7158,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z663,Z4462,Z663,Z663⟩,⟨Z1641,(R (R Z5118 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u63 Z2411 63),(R Z5768 u114 114),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3456,(R Z7355 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R Z7651 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4801 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),(R Z5255 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2667,Z6858,Z2667,Z2667⟩⟩,⟨⟨Z298,(R Z3992 u76 76),(R (R Z7812 u44 44) u108 108),Z298⟩,⟨(R u7 Z1149 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7001,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4183 u20 20) u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1392,(R Z5038 u117 117),Z1392,Z1392⟩,⟨(R (R Z2188 u108 108) u122 122),Z5633,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3306 126),(R (R Z7223 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4566 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2478 u64 64),(R (R Z5803 u114 114) u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3522,Z7390,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3827,(R (R Z7714 u44 44) u108 108),Z87⟩,⟨(R Z966 u84 84),(R (R Z4835 u76 76) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u108 108),(R (R Z5299 u114 114) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6893,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4052 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R Z4952 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,(R (R Z5517 u93 93) u117 117),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7031 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z514,Z4319,Z514,Z514⟩,⟨(R u62 Z1509 62),(R (R Z5063 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2332 109),(R Z5690 u120 120),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4680 u114 114) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R (R Z5160 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2507,(R (R Z5854 u114 114) u120 120),Z2507,Z2507⟩,⟨Z3595,(R Z7451 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3864,(R Z7753 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1078,(R Z4857 u76 76),Z1078,Z1078⟩,⟨Z1939,Z5431,Z1939,Z1939⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4974 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2078,(R Z5540 u93 93),Z2078,Z2078⟩,⟨(R u121 Z3059 121),Z7083,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,(R Z4379 u93 93),Z557,Z557⟩,⟨(R Z1600 u93 93),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2370 u45 45),Z5723,(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3415,Z7300,Z3415,Z3415⟩⟩,⟨⟨Z775,(R Z4739 u76 76),Z775,Z775⟩,⟨(R Z1764 u114 114),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩,⟨Z3649,Z7510,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R (R Z7535 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z783,(R Z4746 u76 76),Z783,Z783⟩,⟨Z1773,Z5210,Z1773,Z1773⟩,⟨Z2632,Z6746,Z2632,Z2632⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3875,(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,(R Z4866 u76 76),Z1088,Z1088⟩,⟨Z1951,(R Z5437 u114 114),Z1951,Z1951⟩,⟨(R u63 Z2827 63),Z6926,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4140 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),Z4980,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2083,(R (R Z5548 u93 93) u120 120),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7128 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4411 u93 93) u120 120),Z620,Z620⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R Z5738 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7323,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z7608 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5237,Z1818,Z1818⟩,⟨Z2656,(R (R Z6835 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z285,(R Z3963 u120 120),Z7789,Z285⟩,⟨(R Z1128 u94 94),(R (R Z4901 u76 76) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z5462,Z1973,Z1973⟩,⟨Z2885,Z6975,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4170 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R Z5009 u120 120),Z1370,Z1370⟩,⟨(R Z2157 u44 44),(R Z5592 u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),Z7173,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z673,Z4528,Z673,Z673⟩,⟨Z1652,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1652,Z1652⟩,⟨Z2432,(R (R Z5775 u114 114) u117 117),Z2432,Z2432⟩,⟨Z3472,Z7364,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R (R Z7663 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u90 Z907 90),(R (R Z4814 u76 76) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1851,Z5266,Z1851,Z1851⟩,⟨Z2674,(R (R Z6865 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),(R Z4010 u76 76),Z7825,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z4923 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5499 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z7007,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,(R Z4199 u93 93),Z484,Z484⟩,⟨(R u90 Z1433 90),(R (R Z5044 u114 114) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2213 u44 44),(R (R Z5647 u117 117) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z705,Z4594,Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,(R Z5812 u117 117),Z2488,Z2488⟩,⟨Z3546,Z7409,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R (R Z7729 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4842 u76 76),Z1041,Z1041⟩,⟨(R u109 Z1902 109),(R Z5310 u120 120),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2744 u61 61),Z6904,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,(R Z4107 u117 117),Z334,Z334⟩,⟨(R Z1229 u84 84),Z4959,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2053,(R Z5523 u93 93),Z2053,Z2053⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z532,Z4330,Z532,Z532⟩,⟨Z1553,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z5702 u117 117) u120 120),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3375,Z7276,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4702,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R (R Z5173 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u57 Z2524 57),(R Z5864 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,Z7466,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7557 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z798,(R (R (R Z4751 u20 20) u76 76) u84 84),Z798,Z798⟩,⟨Z1793,(R Z5222 u93 93),Z1793,Z1793⟩,⟨Z2640,Z6762,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7771,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z4884 u76 76),Z1105,Z1105⟩,⟨Z1955,Z5443,Z1955,Z1955⟩,⟨(R u63 Z2836 63),Z6939,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4146 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4986,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2105 u45 45),(R (R Z5566 u93 93) u114 114),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z3115,(R (R Z7141 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u109 Z632 109),Z4435,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R (R Z5109 u20 20) u84 84) u93 93) u114 114),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5743 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7628 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4774 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z5242,Z1824,Z1824⟩,⟨Z2660,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z290,(R (R (R Z3978 u20 20) u76 76) u84 84),Z7796,Z290⟩,⟨(R u7 Z1137 7),(R (R Z4908 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5470 u120 120),Z1977,Z1977⟩,⟨Z2897,Z6980,Z2897,Z2897⟩⟩,⟨⟨Z436,(R (R (R Z4176 u20 20) u84 84) u117 117),Z436,Z436⟩,⟨Z1375,(R Z5017 u117 117),Z1375,Z1375⟩,⟨(R Z2162 u44 44),Z5598,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3231 63),(R Z7192 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z678,(R Z4541 u120 120),Z678,Z678⟩,⟨(R Z1656 u94 94),(R (R Z5129 u20 20) u84 84),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2452 u127 127),(R Z5780 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3500,Z7370,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7688 u28 28),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,Z5275,Z1860,Z1860⟩,⟨Z2683,(R (R Z6874 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),(R Z4030 u76 76),(R (R Z7838 u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z4928,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z5509 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4218,Z493,Z493⟩,⟨Z1461,(R Z5052 u117 117),Z1461,Z1461⟩,⟨Z2233,Z5663,Z2233,Z2233⟩,⟨Z3333,Z7260,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),(R Z4608 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R (R (R Z5151 u20 20) u84 84) u114 114),Z1706,Z1706⟩,⟨Z2500,(R Z5841 u114 114),Z2500,Z2500⟩,⟨Z3574,Z7439,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R Z7739 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1050,(R Z4847 u76 76),Z1050,Z1050⟩,⟨Z1925,(R Z5421 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6910,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4123 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4963 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,(R (R Z5529 u93 93) u120 120),Z2057,Z2057⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4356 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1560 63),(R (R Z5089 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2348,Z5710,Z2348,Z2348⟩,⟨Z3382,Z7285,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4722 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1753,Z1753⟩,⟨Z2564,Z6497,Z2564,Z2564⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1803,(R Z5226 u93 93),Z1803,Z1803⟩,⟨Z2645,Z6791,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,Z7777,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z4889 u76 76) u114 114),Z1114,Z1114⟩,⟨Z1961,(R Z5450 u117 117),Z1961,Z1961⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6957,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4152 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z4996 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7153,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z654,(R Z4456 u117 117),Z654,Z654⟩,⟨Z1638,(R (R Z5115 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u63 Z2407 63),(R Z5755 u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3451,(R Z7343 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4782 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5248,Z1831,Z1831⟩,⟨Z2664,(R (R Z6852 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z294,(R Z3983 u76 76),(R (R Z7804 u44 44) u108 108),Z294⟩,⟨(R u7 Z1145 7),(R (R Z4912 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5488 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2933 57),Z6990,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1389,Z5027,Z1389,Z1389⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5613 u117 117),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7211 u44 44) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,Z4554,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z5796 u114 114),Z2463,Z2463⟩,⟨Z3506,Z7380,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R (R Z7701 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z958,(R (R Z4832 u76 76) u114 114),Z958,Z958⟩,⟨Z1867,(R Z5295 u120 120),Z1867,Z1867⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z6880 u44 44) u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u76 76),Z7846,(R u71 Z326 71)⟩,⟨Z1191,(R Z4933 u117 117),Z1191,Z1191⟩,⟨(R u71 Z2023 71),(R Z5514 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7026,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z500,(R Z4241 u120 120),Z500,Z500⟩,⟨(R Z1471 u61 61),(R (R Z5060 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2239 u108 108),Z5670,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,Z7266,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4659 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R Z5155 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2504,(R Z5848 u117 117),Z2504,Z2504⟩,⟨Z3591,(R Z7444 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z7746 u28 28),(R Z162 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4854 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,(R Z5426 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2787 62),Z6916,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4132 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R Z4968 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2069,(R Z5537 u93 93),Z2069,Z2069⟩,⟨(R u121 Z3047 121),Z7075,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,Z4364,Z547,Z547⟩,⟨(R u63 Z1572 63),(R (R Z5095 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2365 62),Z5718,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7294,Z3388,Z3388⟩⟩,⟨⟨Z770,(R Z4736 u76 76),Z770,Z770⟩,⟨(R Z1761 u114 114),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2584,(R (R Z6637 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3642,Z7488,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z7598,(R u65 Z24 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,(R (R Z5231 u93 93) u117 117),Z1814,Z1814⟩,⟨Z2649,Z6806,Z2649,Z2649⟩⟩,⟨⟨Z268,(R Z3895 u76 76),Z7781,Z268⟩,⟨(R Z1123 u94 94),(R (R Z4894 u76 76) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,Z5457,Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),Z6968,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4162 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5002,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z3192 62),(R (R Z7163 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z664,(R Z4499 u117 117),Z664,Z664⟩,⟨Z1642,(R (R Z5120 u20 20) u84 84),Z1642,Z1642⟩,⟨(R u63 Z2418 63),(R Z5770 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3458,(R Z7356 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7652,(R u1 Z40 1)⟩,⟨Z859,(R (R Z4807 u76 76) u114 114),Z859,Z859⟩,⟨Z1845,Z5256,Z1845,Z1845⟩,⟨Z2668,(R (R Z6859 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3995 u76 76) u93 93),(R (R Z7813 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5494 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7002,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4184 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,(R Z5039 u120 120),Z1393,Z1393⟩,⟨Z2189,(R Z5634 u117 117),Z2189,Z2189⟩,⟨(R (R Z3315 u120 120) u127 127),Z7239,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z701 u94 94),Z4570,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5141 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5804 u114 114) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,Z7391,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R (R Z7723 u44 44) u108 108),Z88⟩,⟨(R Z967 u84 84),(R Z4836 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5300 u114 114) u120 120),Z1871,Z1871⟩,⟨Z2735,Z6895,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),Z4953,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,(R (R Z5518 u93 93) u120 120),Z2042,Z2042⟩,⟨Z3018,(R (R Z7032 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z515,Z4320,Z515,Z515⟩,⟨(R u62 Z1510 62),(R (R Z5064 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2334 109),Z5691,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3355,Z7271,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4681 u114 114) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨(R u57 Z2509 57),(R Z5855 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7455,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3866,(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z1079,(R (R Z4862 u76 76) u114 114),Z1079,Z1079⟩,⟨Z1945,Z5432,Z1945,Z1945⟩,⟨(R u126 Z2818 126),Z6921,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z4975 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),(R Z5544 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3060 121),Z7084,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4386 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5732 u114 114),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3417,(R (R Z7303 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z777,(R Z4741 u76 76),Z777,Z777⟩,⟨Z1765,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1765,Z1765⟩,⟨Z2619,Z6726,Z2619,Z2619⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33492 ok33492)
