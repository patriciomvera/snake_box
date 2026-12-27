import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 828747003226963980) (lf 57349)) (node (lf 10773348921001831055364) (lf 1117012562409111563) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302214727) (lf 8633941017687197483062) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084331) (lf 9150611997831264501844) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 3539321) (lf 972858889278636052) (lf 1663115)) (node (lf 16040468655) (lf 7822284264148849655836) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573102740) (lf 1026930672914726970) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419363505) (lf 138001058463756) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 136347495235595) (lf 118760007204900) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1116992771199516712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 7896161332227578953792) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 1130511270421233712) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 981871590655615114) (lf 981894678989979720) (lf 127556503666756) (lf 981871590655615114)) (node (lf 117111478853827) (lf 1116987273641410604) (lf 117111478853827) (lf 117111478853827)) (node (lf 17248821465) (lf 8855446071655795523656) (lf 17248821465) (lf 17248821465)) (node (lf 3178773) (lf 7674539163777948139528) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3391835) (lf 828759097855049740) (lf 1335431)) (node (lf 26940786663461) (lf 1117019160485757030) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 125356540198966) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224444023324234301610) (lf 9150639020528540401750) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647199) (lf 3539327) (lf 104463671541782) (lf 647199)) (node (lf 91880723694654925561987088) (lf 8855337961075482624028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1008922871206674490) (lf 1777753) (lf 1777753)) (node (lf 958515) (lf 1130517865746268182) (lf 958515) (lf 958515))) (node (node (lf 1745045) (lf 900819985864507399) (lf 999900283486847014) (lf 1745045)) (node (lf 1414162721943142426) (lf 1117002666804314152) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241820701) (lf 8486484164185122619456) (lf 6241820701) (lf 6241820701)) (node (lf 2056413) (lf 138001864179780) (lf 2056413) (lf 2056413))) (node (node (lf 14832345237) (lf 14630871130) (lf 936856487383924804) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 128657088397396) (lf 15772442787) (lf 15772442787)) (node (lf 3195173) (lf 936849886690279432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 972854491232124940) (lf 2483200005)) (node (lf 783720904639398026) (lf 6715389547731715719196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 8634040096878999814198) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 9150612004428334268512) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 954848888546885643) (lf 8781415875692177211418) (lf 1695919)) (node (lf 1080969475564863632) (lf 8634031075386093895708) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762043093) (lf 1026943867054456890) (lf 136903762043093) (lf 136903762043093)) (node (lf 1728691) (lf 137999849668644) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 475147) (lf 882806693443436586) (lf 7896026205551422750854)) (node (lf 21475369020) (lf 1035945568885194792) (lf 21475369020) (lf 21475369020)) (node (lf 6376087583) (lf 9150666030031676768320) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 981901276059746388) (lf 972885277557702724) (lf 14966579351)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 56631493189671) (lf 125359358771296) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457325) (lf 972852292208869384) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3375473) (lf 828759098391920660) (lf 1368199)) (node (lf 130303739125901) (lf 100066027552796) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 900825483422728250) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1130494775062216712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1450129) (lf 94567328481320) (lf 101166210138148) (lf 1450129)) (node (lf 30239992635415) (lf 9150611967044938924060) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 8043681241621995257920) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1130522264866586662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515657) (lf 954868679756480523) (lf 7969930285327948841008) (lf 1515657)) (node (lf 5570601027) (lf 819749694074175532) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348696) (lf 8855392028460266979400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211529) (lf 7674512142180183867400) (lf 3211529) (lf 3211529))) (node (node (lf 15101075601) (lf 1008923970718318603) (lf 8781623070961850581072) (lf 15101075601)) (node (lf 99740291233317385788735498) (lf 8855491092258906521644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 8486466160781729382484) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375425) (lf 6272559594774731063308) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548869) (lf 3244369) (lf 8191048000041778364428) (lf 548869)) (node (lf 56628540153895) (lf 1035951068658057312) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 7896107283534492270646) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475754) (lf 9150639019429028773972) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 8191327227616722354196) (lf 9887652997285959254020)) (node (lf 12819226791) (lf 8412580074508629049372) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1117002666804314170) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 1130517865075179532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981046450943836164) (lf 864785690750451723) (lf 972891874627551268) (lf 10182981046450943836164)) (node (lf 1515703) (lf 128649974464552) (lf 1515703) (lf 1515703)) (node (lf 120410684874907) (lf 8486457142587358347328) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315055288) (lf 972874284387729456) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 1035937874518523976) (lf 122058139484230) (lf 15944730714125)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 8855464086054305038408) (lf 6913040483) (lf 6913040483)) (node (lf 3211543) (lf 74771488604168) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3211615) (lf 104465953816588) (lf 1335443)) (node (lf 1333091880732508196) (lf 1117024657037197323) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 132505178595529) (lf 136351656640566) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194667) (lf 9150593986731289870426) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187975) (lf 85770966990876) (lf 972859988790263830) (lf 1187975)) (node (lf 91882494649641645356941328) (lf 119857237147676) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53332287348809) (lf 981902372551442490) (lf 53332287348809) (lf 53332287348809)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 954863185621057590) (lf 127556100866086) (lf 14295408773)) (node (lf 4362575917) (lf 15301640232) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 8412724209487914467392) (lf 15101305045) (lf 15101305045)) (node (lf 140754267504860) (lf 138003206357080) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1302559) (lf 15301640203) (lf 114361960628294) (lf 1302559)) (node (lf 1646665) (lf 9150485875051465343020) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 123159664394326) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211559) (lf 1071957875511640072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 1044953870201716748) (lf 10000343173)) (node (lf 1053937981793255562) (lf 94568469331996) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 8634058111277509328950) (lf 14698586323) (lf 14698586323)) (node (lf 7584211023) (lf 9150666047623862812768) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 1008892087498440732) (lf 909828290133966874) (lf 3288473613)) (node (lf 1499315) (lf 8265105201110486532124) (lf 1499315) (lf 1499315)) (node (lf 15101272279) (lf 1053967664244621370) (lf 15101272279) (lf 15101272279)) (node (lf 958549) (lf 16845881380) (lf 958549) (lf 958549))) (node (node (lf 14563860629) (lf 119852807700491) (lf 882806693846089776) (lf 14563860629)) (node (lf 106115691389105) (lf 1035947767908483112) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245099679) (lf 123158724870216) (lf 122610245099679) (lf 122610245099679)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 1581215) (lf 1035944471588290644) (lf 8191327254005001420868) (lf 1581215)) (node (lf 128107668971721) (lf 8043744281021662281772) (lf 128107668971721) (lf 128107668971721)) (node (lf 13208400242012121219110) (lf 136354475212896) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326257) (lf 7969930263337716285448) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 101165002440724) (lf 9740205138888510980100)) (node (lf 129753983303820) (lf 900805692213379100) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762974726246480931749908) (lf 981890277923356730) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1076488969238724782) (lf 138001461084168) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 1105960) (lf 972870983906312228) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 864785690750451752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189211) (lf 8633977051981774651456) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684649324680) (lf 981890277923356683) (lf 107764891713604) (lf 972878684649324680)) (node (lf 13624713411) (lf 8043600165833586163756) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 8634040106774604464200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326217) (lf 8781316786604770230280) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 1080981567373705302) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 900819985864540214) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404873) (lf 8265123246295321624660) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 7231790286609372577804) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 972854491231846412) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1117015861950873696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 8486403093894271664182) (lf 16040730831) (lf 16040730831)) (node (lf 131407546245347) (lf 9150566962934502342742) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 702640716170477700) (lf 3506557) (lf 6494001593950499291158) (lf 702640716170477700)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 15033172026) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419117745) (lf 138001461182484) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537312403) (lf 1008900880973791243) (lf 792724798580326438) (lf 10537312403)) (node (lf 16711622839) (lf 954868679756480552) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 8265105220901695832128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 12752191605) (lf 2056411) (lf 2056411))) (node (node (lf 10478164998020038606868) (lf 1117002667811340360) (lf 999913478834339920) (lf 10478164998020038606868)) (node (lf 954873085387358340) (lf 8486367059599694495788) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504023779) (lf 8855491107652069310536) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 7674593206973476683784) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3408225) (lf 882809989965053964) (lf 1089541)) (node (lf 58827831877675) (lf 864776894657396764) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322158224) (lf 8412670160794827784246) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584194605) (lf 8634112174264247173210) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302667) (lf 819740903416971292) (lf 828753601236353050) (lf 1302667)) (node (lf 132504104607917) (lf 128653330300956) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1080981565829988410) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 1130511268944838682) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 1008906378532012043) (lf 999890383050162214) (lf 10256777031044682629126)) (node (lf 105565935550638) (lf 963886874261880872) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 8486529200181396406336) (lf 1826911) (lf 1826911)) (node (lf 25636487262) (lf 138004682752110) (lf 25636487262) (lf 25636487262))) (node (node (lf 1302683) (lf 15704612970) (lf 972888582937837642) (lf 1302683)) (node (lf 48933703852103) (lf 123156845821996) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132933) (lf 131955757547606) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 999903580008464392) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 7231799298206673846292) (lf 13221666949)) (node (lf 59926672416811) (lf 8412490002516081475612) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134467) (lf 8486511180285328752694) (lf 14430134467) (lf 14430134467)) (node (lf 7449960527) (lf 8855491124144743727206) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 1053928081825431563) (lf 909831588668850202) (lf 5436219409)) (node (lf 12282388627) (lf 8265123215508996046876) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1080990361923141690) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121147479) (lf 1130500274633703462) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376969) (lf 136347495383051) (lf 999900284157935664) (lf 12416376969)) (node (lf 12953526449) (lf 1117015860944044072) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 131954818023496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 7674476113383164837896) (lf 3318163) (lf 3318163))) (node (node (lf 1581213) (lf 1080980466318344203) (lf 999913472794427462) (lf 1581213)) (node (lf 1044949476249731208) (lf 8486484153190006341676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407277777063) (lf 136354743648356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522871) (lf 8191327221019652587528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3506547) (lf 882809990501924884) (lf 1138699)) (node (lf 3288719399) (lf 981870486714007580) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 1053947873035026490) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722499121) (lf 1130525561388253192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570256915) (lf 119852807553035) (lf 972874282441244708) (lf 5570256915)) (node (lf 105015777091751) (lf 981879282806915112) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625001034) (lf 117660629778496) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1693419988264583256) (lf 1130517867088445482) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 1053947873035026443) (lf 118760007991384) (lf 50031738724379)) (node (lf 15235375299) (lf 11543199788) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 8412697192288196706376) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260685) (lf 7231799291609604079624) (lf 3260685) (lf 3260685))) (node (node (lf 15235080355) (lf 1008926169741606923) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398212746) (lf 1026920777309962294) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136904835899593) (lf 9150566961834990714964) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 7969660049559096819724) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 828755799320117260) (lf 1204357)) (node (lf 1035923583015338118) (lf 1080989262411497483) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978771065200842) (lf 116560447045686) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 131407411765419) (lf 8855446079352376918102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 3408255) (lf 101165136658454) (lf 253969)) (node (lf 62126769446957) (lf 8043681221830785957916) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 16107044922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107209818288) (lf 1130500273559961622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1286293) (lf 1116987273641295883) (lf 101166210400294) (lf 1286293)) (node (lf 16711688377) (lf 1035933474257109032) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 8855401031261475225664) (lf 6241869909) (lf 6241869909)) (node (lf 761917) (lf 138002669437008) (lf 761917) (lf 761917))) (node (node (lf 10537361549) (lf 14362402902) (lf 1071975470918910040) (lf 10537361549)) (node (lf 1026937276696404100) (lf 109962706092076) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772475619) (lf 119860995244116) (lf 15772475619) (lf 15772475619)) (node (lf 3375389) (lf 7969786148149640167432) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 972881982512627724) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 981870486713860124) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080987069898621072) (lf 8043744286519220420662) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906726061) (lf 9150639022727563657306) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 900805696441352220) (lf 7674611231267590848538) (lf 1433735)) (node (lf 1080969475564880044) (lf 8043735265026314502172) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691900403601495457864) (lf 1035947767908483130) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056403) (lf 999883787524096026) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1080963973643681803) (lf 1044953871946547238) (lf 14429642899)) (node (lf 105015575691422) (lf 1053958868151468072) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001951) (lf 8855473088855513284672) (lf 53332690001951) (lf 53332690001951)) (node (lf 17248952545) (lf 138004682096710) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671579287) (lf 16643981323) (lf 999917877283504216) (lf 10671579287)) (node (lf 44535120437257) (lf 131952938975276) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757741859012) (lf 126458467762266) (lf 129757741859012) (lf 129757741859012)) (node (lf 3195179) (lf 7969876220142187741192) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3162479) (lf 828753600833699860) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9150359765465805717532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 9150611981338590085174) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 16845881461) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 972862187813519386) (lf 14026940557)) (node (lf 12349489300) (lf 8634085118581622439964) (lf 12349489300) (lf 12349489300)) (node (lf 14564368585) (lf 1117024657037197370) (lf 14564368585) (lf 14564368585)) (node (lf 974903) (lf 1130511269750145062) (lf 974903) (lf 974903))) (node (node (lf 1515669) (lf 900825483422728203) (lf 936845484885590064) (lf 1515669)) (node (lf 1153027620231119024) (lf 1117019159478976552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690051161) (lf 8265096218100487585864) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 6493920521460625080328) (lf 3514795) (lf 3514795))) (node (node (lf 15101075613) (lf 981902375571374166) (lf 127558247759942) (lf 15101075613)) (node (lf 1663051) (lf 8855446056262632734764) (lf 1663051) (lf 1663051)) (node (lf 1071984270166999206) (lf 136355548954736) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473723) (lf 5534689831825006821388) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 3424633) (lf 7969876226739257507860) (lf 614411)) (node (lf 7449468967) (lf 1080949679992553500) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 954873077803057210) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192107241) (lf 1130494775330652172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 126450682626059) (lf 114361557975076) (lf 14161207443)) (node (lf 105015642742935) (lf 1116987273641295912) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 126456722931776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956300009) (lf 101166881873968) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120407194837147) (lf 13422362635) (lf 107764488126532) (lf 120407194837147)) (node (lf 55531042054213) (lf 1026915279751823404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 9150566955237920948296) (lf 15101305049) (lf 15101305049)) (node (lf 3244303) (lf 7969669054559328321544) (lf 3244303) (lf 3244303))) (node (node (lf 55528088969251) (lf 1035947770391609434) (lf 55528088969251) (lf 55528088969251)) (node (lf 5436465227) (lf 7896071254737473241142) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 8855446078252865290324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260743) (lf 828744804203675660) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 855768600991186956) (lf 90117)) (node (lf 10773348923200854310916) (lf 1026943869403299936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 59930565173291) (lf 8855473099850629562452) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 999880487445512212) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 7896071240443822080028) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1035937872303685690) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 138001461116940) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190509587) (lf 136348770959400) (lf 15570812964) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 109955995090984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 8043735284817523802176) (lf 122610245066955) (lf 122610245066955)) (node (lf 136904835801273) (lf 138000521019440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981870491076804746) (lf 1008916276754251848) (lf 1071964475802632260) (lf 981870491076804746)) (node (lf 125907571876035) (lf 7379562415175108132908) (lf 125907571876035) (lf 125907571876035)) (node (lf 17248821457) (lf 9150593976835685220424) (lf 17248821457) (lf 17248821457)) (node (lf 3195157) (lf 7969687068957837836296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3440987) (lf 855780695619272716) (lf 1597575)) (node (lf 22542605918217) (lf 1080992560946429963) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502259728) (lf 126456051843126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224435015574619766954) (lf 9150666042126304673878) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 647215) (lf 9060024331) (lf 972881983183716374) (lf 647215)) (node (lf 91882494582086001678942224) (lf 9150485866255372320796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 1026937269984591930) (lf 53332287348821) (lf 53332287348821)) (node (lf 974947) (lf 1130525562327777302) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 900819990092513334) (lf 127555698212902) (lf 10537312389)) (node (lf 4362575931) (lf 14227767336) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 8634058116775067467840) (lf 15101305051) (lf 15101305051)) (node (lf 2105581) (lf 16845881414) (lf 2105581) (lf 2105581))) (node (node (lf 14832345229) (lf 15033491552) (lf 972885284402954308) (lf 14832345229)) (node (lf 98531217821732469624815622) (lf 8412616112101741101100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 131955623329876) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 972878683709308936) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 1044946173620207628) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 774704901707366428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 9150548930943806783542) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929895) (lf 8855473106447699329120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 963856091224653852) (lf 8191147086930162090010) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8855392004271011168284) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1053965465221333050) (lf 14564384981) (lf 14564384981)) (node (lf 1126035161941164210) (lf 96764875374628) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1237141) (lf 1138746) (lf 101166478835754) (lf 1237141)) (node (lf 175926223011888) (lf 1117010363385823272) (lf 175926223011888) (lf 175926223011888)) (node (lf 105784551419033653416149022) (lf 116561655005256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 1130525566220091472) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 981901276328181844) (lf 999906875724578884) (lf 14966841503)) (node (lf 114912455598217) (lf 8634031084182186917932) (lf 114912455598217) (lf 114912455598217)) (node (lf 65428391780423) (lf 126458870415456) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178801) (lf 999873890375745544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3408241) (lf 7231916391796985692180) (lf 1122313)) (node (lf 96768634470540) (lf 7822239228152575868956) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132995510293) (lf 12885426234) (lf 51132995510293) (lf 51132995510293)) (node (lf 8855513644349823500462) (lf 1130496974085505032) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1712273) (lf 3892641803) (lf 91264163037220) (lf 1712273)) (node (lf 65424633159703) (lf 9150638988642703196188) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 8265042170506912530496) (lf 16711885001) (lf 16711885001)) (node (lf 16712130775) (lf 1130525563401519142) (lf 16712130775) (lf 16712130775))) (node (node (lf 1777801) (lf 954868683447631936) (lf 1044949474571059248) (lf 1777801)) (node (lf 5033746499) (lf 7084369473998944649260) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348688) (lf 9150539933640156676168) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 7969660047360073564168) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880251736208) (lf 1035945571099918422) (lf 1044957173836922968) (lf 1008911880251736208)) (node (lf 120410416439491) (lf 9150638997438796218412) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 8634040113371674230868) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408193) (lf 6493920523659648335884) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 1044919785340747788) (lf 155659)) (node (lf 56628540137507) (lf 1053965465221333003) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 8043681236124437119030) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535279146) (lf 9150666041026793046100) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293082253) (lf 3416479) (lf 1044953870738587668) (lf 95118293082253)) (node (lf 16040452263) (lf 8486367050803601473564) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 14227767354) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303419314385) (lf 1130525561656688652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243039678052057092) (lf 900814492534374444) (lf 999917870841004068) (lf 1243039678052057092)) (node (lf 16711622839) (lf 136347495383080) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 8855392024062220468288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531562716496056) (lf 1130522265537675312) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537051025429) (lf 1053952273028038728) (lf 15570763846) (lf 33537051025429)) (node (lf 125907571875973) (lf 8043645201829859950636) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 9150611991234194735176) (lf 7181475939) (lf 7181475939)) (node (lf 3227927) (lf 936823494652755976) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3277151) (lf 101164465569804) (lf 1597587)) (node (lf 1333091880732491784) (lf 1117024658312331376) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 132506252353737) (lf 7896161326730020814902) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315742821) (lf 8486529214475047567450) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 85764591550475) (lf 127553415725078) (lf 1302673)) (node (lf 106114751783085) (lf 123155772080156) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 1008923970718318650) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 963870384875814966) (lf 7969876236634862157862) (lf 1237015)) (node (lf 4362575901) (lf 15435874344) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8486511185782886891584) (lf 15101304989) (lf 15101304989)) (node (lf 210014640652382) (lf 138003609010270) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2080595991) (lf 15301959780) (lf 118760007204934) (lf 2080595991)) (node (lf 44535120453701) (lf 116559775957036) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 125358687682646) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227943) (lf 104462732017672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3539303) (lf 8781623033578455236620) (lf 13221568645)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 8855419040162426601526) (lf 14295916739) (lf 14295916739)) (node (lf 7584210991) (lf 8855473108646722584676) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 1008892084880637963) (lf 936849887898239002) (lf 5435957261)) (node (lf 1466531) (lf 8486466129995403804700) (lf 1466531) (lf 1466531)) (node (lf 136903762043081) (lf 1080989262411497530) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 138002265882660) (lf 2023543) (lf 2023543))) (node (node (lf 1237129) (lf 128649974464523) (lf 101166881488944) (lf 1237129)) (node (lf 12953575609) (lf 1053962166686400552) (lf 12953575609) (lf 12953575609)) (node (lf 1008928926708973774) (lf 125357748158536) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260675) (lf 5460866824533992112136) (lf 3260675) (lf 3260675))) (node (node (lf 1843359) (lf 1053958868151468043) (lf 1044953873959813188) (lf 1843359)) (node (lf 128107132035209) (lf 8265105209906579554348) (lf 128107132035209) (lf 128107132035209)) (node (lf 13208400238163494748198) (lf 126459138850916) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359031) (lf 8191291192222633558024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 936849887495585812) (lf 79791760605864921497911300)) (node (lf 129754184654988) (lf 10469457948) (lf 129754184654988) (lf 129754184654988)) (node (lf 102762974726248130400518164) (lf 1008911876090232890) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 137997836664840) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 116557292929064) (lf 101166881308708) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 11543085096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278171) (lf 8855337980866691924032) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577650871) (lf 138001461362730) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1008911878707740736) (lf 12752191558) (lf 1269787)) (node (lf 14161584323) (lf 8412535047308448284716) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 8855401035659521736776) (lf 15101321437) (lf 15101321437)) (node (lf 3178765) (lf 5682272789415183171592) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 1080981565829988363) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398212802) (lf 12214288438) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835915977) (lf 8412697198885266473044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 666609715362562060) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 828753600296828940) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1117015860944044043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 8633977046484216512566) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245323) (lf 8412724221582542372950) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774698310208405636) (lf 3539325) (lf 828753600967917590) (lf 774698310208405636)) (node (lf 62126769446959) (lf 109961632350236) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511405016791359471638) (lf 15301640250) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818464107210014928) (lf 1130488178931875862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117108525670547) (lf 1035922481624170540) (lf 7969786164642314584102) (lf 117108525670547)) (node (lf 1581241) (lf 963875879145439272) (lf 1581241) (lf 1581241)) (node (lf 9224371956382669815962) (lf 8412679173491640680512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 958573) (lf 16845881528) (lf 958573) (lf 958573))) (node (node (lf 10478164998020038606860) (lf 14228185172) (lf 127557308973136) (lf 10478164998020038606860)) (node (lf 1026930679425286276) (lf 8633941012189639344172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772459235) (lf 9150639012831959007304) (lf 15772459235) (lf 15772459235)) (node (lf 3195163) (lf 7969741112153366380552) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3440993) (lf 104463000453132) (lf 872488965)) (node (lf 58827831894059) (lf 10469310492) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080978823360086160) (lf 8486457137089800208438) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315693613) (lf 8855473103149164445786) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 85770967138332) (lf 6494019610548032061466) (lf 1433739)) (node (lf 132503030833297) (lf 131951865233436) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 1117010363385823290) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 137999044624410) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 1026920779927552054) (lf 127554489466918) (lf 10256777044238822162438)) (node (lf 105565935550622) (lf 981901273039798312) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034775) (lf 8855464081656258527296) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018097) (lf 138002265882694) (lf 17249018097) (lf 17249018097))) (node (node (lf 1302679) (lf 16107233392) (lf 972891881472720976) (lf 1302679)) (node (lf 44535120453641) (lf 125355869110316) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062977070778040516) (lf 136353804124246) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408169) (lf 127556100620296) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3457387) (lf 104463537045524) (lf 1105927)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 9150639029324633423974) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 936853186433122330) (lf 9731940489)) (node (lf 12416606357) (lf 8412697168098940895260) (lf 12416606357) (lf 12416606357)) (node (lf 136904298930389) (lf 1117019159478976570) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147447) (lf 101166210785318) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860617) (lf 136348770959418) (lf 972881984928546864) (lf 14563860617)) (node (lf 141300197695665) (lf 1035953265466703912) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 136352864600136) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326211) (lf 7969624018563054534664) (lf 3326211) (lf 3326211))) (node (node (lf 1843357) (lf 1117009264881107028) (lf 127557308121158) (lf 1843357)) (node (lf 1044953874296242312) (lf 8634058105779951190060) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 135805324288167) (lf 136354877866086) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359035) (lf 1044953869933281288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3252619) (lf 972881983049498644) (lf 106507)) (node (lf 7449485359) (lf 1026906483658801180) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 1080969471201902650) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662171728) (lf 1130484879725854732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403094675) (lf 123154362794024) (lf 12752191524) (lf 10403094675)) (node (lf 105015777091735) (lf 1008900880973791272) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625000986) (lf 119859653066816) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 206716307161204) (lf 1130525563669954602) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738740763) (lf 1080969471201902603) (lf 122058542874718) (lf 50031738740763)) (node (lf 1017928978064244931) (lf 954857684640153644) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101321425) (lf 8486484168583169130568) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 675614715594063880) (lf 3326221) (lf 3326221))) (node (node (lf 12013887651) (lf 1008926172627337306) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173196812426) (lf 1116992771199549494) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803273) (lf 8412724220483030745172) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 855777397084340236) (lf 1335429)) (node (lf 1035927981061849222) (lf 1117018059967332363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 9150593984532266614870) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 3441023) (lf 936849887629803542) (lf 647185)) (node (lf 35737416572945) (lf 8265042150715703230492) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108004270019068054) (lf 16643981370) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445818464106941382832) (lf 138001058545686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295474325) (lf 1116987274916986924) (lf 909828290939273254) (lf 14295474325)) (node (lf 1414163272303001642) (lf 1116998268757737512) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241869853) (lf 9150548936441364922432) (lf 6241869853) (lf 6241869853)) (node (lf 1711431637323710524) (lf 138003608961118) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14832345243) (lf 14362001419) (lf 127558248497246) (lf 14832345243)) (node (lf 56630687899719) (lf 7822320301741961707564) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 123159530176596) (lf 15504007363) (lf 15504007363)) (node (lf 3490077) (lf 104465953783816) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 999903580276899852) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1008892084880736284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 9150666044325327929434) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 10470088732) (lf 7969759136447480545306) (lf 1695879)) (node (lf 1080961229026328720) (lf 8265096193911231774748) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900407449987498056) (lf 1053962166686400570) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056371) (lf 1130525562596212762) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 1116992772206690358) (lf 855780697632538666) (lf 14429708439)) (node (lf 1581121) (lf 1117009263874179112) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 9150620994035402981440) (lf 6510338079) (lf 6510338079)) (node (lf 17248952513) (lf 1130517869235929162) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095707) (lf 16644137080) (lf 127557845893208) (lf 12819095707)) (node (lf 48933166948361) (lf 136350985551916) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757943210180) (lf 128657491050586) (lf 129757943210180) (lf 129757943210180)) (node (lf 3244331) (lf 8191237149027105013768) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3244399) (lf 7231871355800711905300) (lf 581639)) (node (lf 90673421238059478307651596) (lf 819740897981153308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132995625029) (lf 9150620988537844842550) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411994831) (lf 1130484879457419272) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187977) (lf 1116978477548142603) (lf 7674755346455666966554) (lf 1187977)) (node (lf 1458324) (lf 9150593952646429409308) (lf 1458324) (lf 1458324)) (node (lf 16711885013) (lf 109964048269376) (lf 16711885013) (lf 16711885013)) (node (lf 7986798679) (lf 137999849930790) (lf 7986798679) (lf 7986798679))) (node (node (lf 1777813) (lf 12886007872) (lf 972874282441424944) (lf 1777813)) (node (lf 1597507) (lf 1080992560946429992) (lf 1597507) (lf 1597507)) (node (lf 53332690051153) (lf 8412670170690432434248) (lf 53332690051153) (lf 53332690051153)) (node (lf 3547567) (lf 828743704423596040) (lf 3547567) (lf 3547567))) (node (node (lf 1581201) (lf 981902372551442443) (lf 8191327257303536304202) (lf 1581201)) (node (lf 12175256455500754599946) (lf 9150593961442522431532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108013067185963174) (lf 8043744303011894837332) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506491) (lf 5682263784414951669772) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155211) (lf 3449251) (lf 8191237155624174780436) (lf 1155211)) (node (lf 11879702699) (lf 1116978477548388380) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217428) (lf 963880277192015930) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303419363561) (lf 1130496974353940492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013756563) (lf 128652189450280) (lf 122058139484196) (lf 12013756563)) (node (lf 135802505322663) (lf 12214255656) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350219) (lf 128655746220096) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303956299961) (lf 138001058758704) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407060603027) (lf 954873081225707592) (lf 936856486981271620) (lf 120407060603027)) (node (lf 55531042021381) (lf 1035922479140782124) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 8412724213885960978504) (lf 15101305041) (lf 15101305041)) (node (lf 3260687) (lf 8191029983444245594120) (lf 3260687) (lf 3260687))) (node (node (lf 55528357437477) (lf 1053962166686400523) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 8043645207327418089526) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465800) (lf 9150593983432754987092) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293511) (lf 855766401967898636) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 693631313126834188) (lf 155653)) (node (lf 1368103) (lf 1026943867054456843) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 109963377180726) (lf 7449731147) (lf 7449731147)) (node (lf 61030076604459) (lf 9150621005030519259220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 127553281507348) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 8043645193033766928412) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1053952271081603130) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856721) (lf 137998105100300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190509573) (lf 819749693805658123) (lf 114354578571300) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 119852807700520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 8265096213702441074752) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315186392) (lf 1130514568956166192) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 981871590588432522) (lf 1026930675263766600) (lf 114361557975110) (lf 981871590588432522)) (node (lf 125908377182403) (lf 105564659515436) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191888) (lf 8486529204579442917448) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227925) (lf 101164196855816) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7969786150348663422988) (lf 1204363)) (node (lf 26940786663433) (lf 1117021359777448042) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540187664) (lf 128655075131446) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224444022773874507946) (lf 8412724223781565628506) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81605370723245044590002182) (lf 109960223064075) (lf 999903580947988502) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 116558702215196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 1080980466318344250) (lf 48934106603593) (lf 48934106603593)) (node (lf 974931) (lf 138004279771158) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 12214919222) (lf 1071957877524906022) (lf 117108525670533)) (node (lf 4094124077) (lf 14630469672) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 8855419045659984740416) (lf 14832853205) (lf 14832853205)) (node (lf 2105565) (lf 138002266832970) (lf 2105565) (lf 2105565))) (node (node (lf 121506572181645) (lf 15033171979) (lf 999906882167226436) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 8633977040986658373676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930162520133) (lf 136353669906516) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309861) (lf 999900281473581064) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 8781559983183671934988) (lf 4630814725)) (node (lf 1053937981860438154) (lf 7084324429206577840156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102157552558725185994768402) (lf 8412697182392592056374) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211051) (lf 9150621011627589025888) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 963856087935844363) (lf 104465953931290) (lf 1187857)) (node (lf 3959873587) (lf 9150539909450900865052) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509769) (lf 1117015860944044090) (lf 123709622509769) (lf 123709622509769)) (node (lf 991349) (lf 138000520839204) (lf 991349) (lf 991349))) (node (node (lf 10134659209) (lf 116557292929082) (lf 972881984525893674) (lf 10134659209)) (node (lf 21475369008) (lf 1008926169741606952) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195735) (lf 117661166649416) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 138004280246352) (lf 3195139) (lf 3195139))) (node (node (lf 1302685) (lf 1008922873824018516) (lf 127556502732868) (lf 1302685)) (node (lf 128107668906181) (lf 8855392013067104190508) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029808136231) (lf 128657893703776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 127552476200968) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 792714902975676436) (lf 40134926016521)) (node (lf 129754184655018) (lf 8043600157037493141532) (lf 129754184655018) (lf 129754184655018)) (node (lf 102762974726248130400632900) (lf 954868679756480570) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913600174) (lf 1130500272620437512) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14027202705) (lf 109960223064104) (lf 972868784883023908) (lf 14027202705)) (node (lf 1396180759362289702) (lf 9150666010240467468316) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9150593986187843240136) (lf 8412616123096857378880) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130743) (lf 138004279902246) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777849) (lf 963875882433953856) (lf 8191327243009885143088) (lf 1777849)) (node (lf 5570650179) (lf 7379517379178834346028) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401457315920) (lf 8265105225299742343240) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 8191020976244990836744) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 1053959967663112203) (lf 8781650096957661364312) (lf 1335331)) (node (lf 129206509461699) (lf 9150666019036560490540) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108608659657) (lf 8855401042256591503444) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440961) (lf 828743704692031500) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3342675) (lf 8781343810401557757964) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1080987064931844192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 8265042165009354391606) (lf 14027448523) (lf 14027448523)) (node (lf 13355929156955920744490) (lf 8412697199984778100822) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293049477) (lf 3441021) (lf 828747003898052630) (lf 95118293049477)) (node (lf 16040583343) (lf 8633941003393546321948) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 14362001466) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314353) (lf 1130496974890811412) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220755) (lf 11543085067) (lf 828755801064947750) (lf 1220755)) (node (lf 12953526455) (lf 900825483422728232) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 9150539929242110165056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058409375531192) (lf 1130525564072607792) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537050976269) (lf 1053952273296474184) (lf 130854232637510) (lf 33537050976269)) (node (lf 125908377182341) (lf 8265006130714777223212) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 8634112164368642523208) (lf 6778806339) (lf 6778806339)) (node (lf 3277079) (lf 828753600028393480) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3318163) (lf 909828289194442764) (lf 1597603)) (node (lf 1400875) (lf 774704900767809564) (lf 1400875) (lf 1400875)) (node (lf 132505178546321) (lf 8043735279319965663286) (lf 132505178546321) (lf 132505178546321)) (node (lf 7315742765) (lf 8634103167064992415834) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 774704900767711243) (lf 7969930271034297679894) (lf 1433745)) (node (lf 132503030849709) (lf 125354795368476) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 1026938369496236090) (lf 66526426882121) (lf 66526426882121)) (node (lf 13651122103079349665842) (lf 138001058578458) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 47832446984211) (lf 981884780365135883) (lf 936839987327451174) (lf 47832446984211)) (node (lf 4094009373) (lf 16107044904) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 8634085138372831739968) (lf 14832803997) (lf 14832803997)) (node (lf 25636552814) (lf 15570813045) (lf 25636552814) (lf 25636552814))) (node (node (lf 6375596059) (lf 15435874315) (lf 122058542137414) (lf 6375596059)) (node (lf 48933166964805) (lf 117659287601196) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382180388) (lf 126458199326806) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260711) (lf 936853185225162760) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 1071984264059142156) (lf 10000375941)) (node (lf 26941055131685) (lf 7895981168451274506268) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 9150566945342316298294) (lf 14295916691) (lf 14295916691)) (node (lf 7449960551) (lf 9150621013826612281444) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473609) (lf 1026906483658555403) (lf 999900282681540634) (lf 3288473609)) (node (lf 1466515) (lf 8855401011470265925660) (lf 1466515) (lf 1466515)) (node (lf 14564384969) (lf 1117018059967332410) (lf 14564384969) (lf 14564384969)) (node (lf 991351) (lf 138003608223780) (lf 991351) (lf 991351))) (node (node (lf 1515671) (lf 131948912001035) (lf 936849889374634032) (lf 1515671)) (node (lf 12953575601) (lf 1117012562409111592) (lf 12953575601) (lf 12953575601)) (node (lf 8265145767599913156766) (lf 126457259802696) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3285391) (lf 828739306377019400) (lf 3285391) (lf 3285391))) (node (node (lf 15101075615) (lf 1053958870366240852) (lf 1044957172494745668) (lf 15101075615)) (node (lf 1044953874766045380) (lf 8265123224305089069100) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 128108608643239) (lf 128658162139236) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 1044949471886704648) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205152083120300038) (lf 3391859) (lf 972878684514615316) (lf 9740205152083120300038)) (node (lf 1433647) (lf 954848888547131420) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 1026926274868150330) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946257) (lf 1130517864806744072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812127763) (lf 116553870016523) (lf 104465416192036) (lf 1812127763)) (node (lf 105015777091763) (lf 954857684640038952) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 9150485886046581620800) (lf 52232909905947) (lf 52232909905947)) (node (lf 1117028512710705334) (lf 138000118366250) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 32437539397651) (lf 1008911876090232843) (lf 111063426596938) (lf 32437539397651)) (node (lf 15235326147) (lf 9150404810258172526636) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 9150548940839411433544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 6124994647185017716744) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 954863182198292534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 8486484175180238897236) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 7453151215494289850380) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 855775198061051916) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035953267681312868) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 8855337975369133785142) (lf 16040714443) (lf 16040714443)) (node (lf 130307900137643) (lf 8486511197877514797142) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 774704907479523466) (lf 3359103) (lf 828759098526138390) (lf 774704907479523466)) (node (lf 35737416605737) (lf 7822320292945868685340) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621101266) (lf 15435874362) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445818464107210014896) (lf 1130494776001740822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295408787) (lf 1053936880133685292) (lf 104465954029606) (lf 14295408787)) (node (lf 16711688377) (lf 981890277923356712) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 8486466149786613104704) (lf 1810525) (lf 1810525)) (node (lf 893021) (lf 16845832262) (lf 893021) (lf 893021))) (node (node (lf 85837127663780156267462668) (lf 14227767307) (lf 999917876880851032) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 8855301941074556616748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 9150666034429723279432) (lf 15369789635) (lf 15369789635)) (node (lf 3244315) (lf 828759097586614280) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 909831587729326092) (lf 1409359877)) (node (lf 58827831861283) (lf 954848888546983964) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670224) (lf 8855392018564662329398) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177963) (lf 9150621008329054142554) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 85765799510027) (lf 828755800259641370) (lf 1695883)) (node (lf 132504104607889) (lf 136349911810076) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 1008926169741606970) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 1130514567479771162) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1053942377691824182) (lf 7969930279830390702118) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 1008922871206674472) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338139) (lf 9150611986836148224064) (lf 6510338139) (lf 6510338139)) (node (lf 17249018081) (lf 138002668585030) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564831) (lf 16107044875) (lf 999913479236993104) (lf 1564831)) (node (lf 48933166964745) (lf 126455380754476) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757943210210) (lf 123159932829786) (lf 129757943210210) (lf 129757943210210)) (node (lf 3522857) (lf 882780298453483528) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73735) (lf 3506539) (lf 81368558370836) (lf 73735)) (node (lf 26941055082509) (lf 8633850931400998748188) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 9150593966940080570422) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090855) (lf 9150666050922397696102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 1080949681536499740) (lf 972881983452151834) (lf 1187981)) (node (lf 1507506) (lf 8486484144393913319452) (lf 1507506) (lf 1507506)) (node (lf 15101272277) (lf 1080992560946430010) (lf 15101272277) (lf 15101272277)) (node (lf 974951) (lf 138001058676774) (lf 974951) (lf 974951))) (node (node (lf 14564139159) (lf 900825483422728199) (lf 882802288686039088) (lf 14564139159)) (node (lf 17248559289) (lf 1053968763756265512) (lf 17248559289) (lf 17248559289)) (node (lf 1004422578034032798) (lf 7896161336625625464904) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3449251) (lf 5534689829625983565832) (lf 3449251) (lf 3449251))) (node (node (lf 12953297041) (lf 1117009263874179083) (lf 999917870841004102) (lf 12953297041)) (node (lf 1044953874766045320) (lf 8855419034664868462636) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1108016365787996386) (lf 131957099724906) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391803) (lf 8781623031379431981064) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 3375481) (lf 882786895523250196) (lf 221195)) (node (lf 3154468903) (lf 1035913683047759900) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1116998268757737530) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171696) (lf 1130488178260787212) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403111059) (lf 123151745089547) (lf 107764488110116) (lf 10403111059)) (node (lf 101717107859607) (lf 1035922479140667432) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955624935450) (lf 123158187999296) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1693419988264583256) (lf 138004279935018) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 1116998268757737483) (lf 15570813112) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 963864884029112364) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 8634058121173113978952) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 7453160220494521352200) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 1026940568519524363) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 7379562420672666271798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 8486511196778003169364) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211591) (lf 1044916486805815308) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 7453250294686092181516) (lf 1597573)) (node (lf 1035927981531652230) (lf 1117018061242564708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 119858981978166) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234498250) (lf 9150611998930776129622) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253959) (lf 3473791) (lf 972878684648833046) (lf 253959)) (node (lf 62126769446953) (lf 8412616103305648078876) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568621101206) (lf 963886874261880890) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445818463007429755056) (lf 138001461198870) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220741) (lf 100059450884107) (lf 936849888703545382) (lf 1220741)) (node (lf 1414163272303001626) (lf 13422362664) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510321749) (lf 8265123235300205346880) (lf 6510321749) (lf 6510321749)) (node (lf 2105595) (lf 16846225592) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 14362435670) (lf 1071978769453793374) (lf 86322065875085)) (node (lf 56630687883331) (lf 7896107278036934131756) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 125358553464916) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 882806691161735176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 1071961174314958860) (lf 2483134469)) (node (lf 129204361732267) (lf 1080949679992406044) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 8412679167994082541622) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 8486529217773582450784) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 10470121500) (lf 8191120065332397817882) (lf 1433759)) (node (lf 8855301943827497320592) (lf 8412670146501176623132) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509781) (lf 1080983764853276730) (lf 123709622509781) (lf 123709622509781)) (node (lf 1859795) (lf 138004279803930) (lf 1859795) (lf 1859795))) (node (node (lf 14429905047) (lf 105557411708939) (lf 7969786166841337839658) (lf 14429905047)) (node (lf 175926223011888) (lf 981902372551442472) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087639) (lf 8855491103254022799424) (lf 6376087639) (lf 6376087639)) (node (lf 17248821441) (lf 1130522267282505802) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 963886877550231636) (lf 127558248546398) (lf 14966579355)) (node (lf 48933703852041) (lf 7896161321232462676012) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 131956025983066) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1044942874816839688) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3285391) (lf 747678906701889556) (lf 1122439)) (node (lf 90673421238059478307602444) (lf 7084369465202851627036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51133264076869) (lf 9150639002936354357302) (lf 51133264076869) (lf 51133264076869)) (node (lf 131407411994799) (lf 1130485978969063432) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 8191291202118238208026) (lf 11879456905)) (node (lf 1507476) (lf 8634103132980131954716) (lf 1507476) (lf 1507476)) (node (lf 136904298930377) (lf 7822320312737077985344) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 1130514568285077542) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563844233) (lf 12885426187) (lf 999895880608301104) (lf 14563844233)) (node (lf 4765294659) (lf 1117021358502264872) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 8486457146985404858440) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707))) (node (node (lf 1843345) (lf 981902375839809622) (lf 8191327260602071187536) (lf 1843345)) (node (lf 12175328513094792527882) (lf 9150611975841031946284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108016365787996326) (lf 8265105231896812109908) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522875) (lf 666609713080860684) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1269899) (lf 3473785) (lf 1044942875622146068) (lf 1269899)) (node (lf 11879702695) (lf 7379562406379015110684) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 981894675969933370) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192074449) (lf 792710508083281932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 131950455947304) (lf 15570763812) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 981884780365135912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 131954281152576) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 104465416757296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 711654513434574986) (lf 954873081494143048) (lf 972885284000301124) (lf 711654513434574986)) (node (lf 11953868501719538221060) (lf 1053936877918699564) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345441489) (lf 8486511190180933402696) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293455) (lf 1044917586049024008) (lf 3293455) (lf 3293455))) (node (node (lf 10773096719422698307588) (lf 1053962168901124186) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6376005711) (lf 8412580088802280210486) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621449416) (lf 8486529211176512684116) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342663) (lf 6125012663782550487052) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7453178237092054122508) (lf 286725)) (node (lf 30239321546787) (lf 1026943869671735392) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 7822320307239519846454) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535475786) (lf 8855491114249139077204) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 7969930269934786052116) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1080973869248479290) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856689) (lf 1130514566540247052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243008891726479364) (lf 94561892663307) (lf 118753161953316) (lf 1243008891726479364)) (node (lf 12953526455) (lf 126450682773544) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 8412670166292385923136) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410315186360) (lf 1130517867491098672) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 1026930675532202056) (lf 118759604551750) (lf 1286173)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 8634103157169387765832) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 104462731739144) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1044931879968833548) (lf 1335435)) (node (lf 26940786647049) (lf 1117024658043895920) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298454544) (lf 131953610063926) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941613) (lf 8855446081551400173658) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 117656804573195) (lf 7969876227838769135638) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 117658213859356) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426882133) (lf 1117009263874179130) (lf 66526426882133) (lf 66526426882133)) (node (lf 811091) (lf 1130494776270176282) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 12214951990) (lf 972881984257458214) (lf 14295474325)) (node (lf 4094124061) (lf 15033172008) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 9150566950839874437184) (lf 14832853149) (lf 14832853149)) (node (lf 1941725) (lf 138002669486160) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 15033524320) (lf 127556503715908) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 8855337969871575646252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 119861129461846) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162407) (lf 127555697967112) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 8781587004781436207116) (lf 9463472261)) (node (lf 1053936882281627786) (lf 7379472334386467536924) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430150867) (lf 8486484158687564480566) (lf 14430150867) (lf 14430150867)) (node (lf 7584211047) (lf 9150639026026098540640) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 101165405093914) (lf 1140957193)) (node (lf 3691405347) (lf 8043744272225569259548) (lf 3691405347) (lf 3691405347)) (node (lf 136904298930391) (lf 1035953265466703930) (lf 136904298930391) (lf 136904298930391)) (node (lf 958565) (lf 16845832228) (lf 958565) (lf 958565))) (node (node (lf 12416376981) (lf 117656804573242) (lf 104465954111536) (lf 12416376981)) (node (lf 175926223011888) (lf 1026940568519524392) (lf 175926223011888) (lf 175926223011888)) (node (lf 122610245099727) (lf 119860189937736) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227907) (lf 138004280361054) (lf 3227907) (lf 3227907))) (node (node (lf 15100797085) (lf 1026937269984591883) (lf 7969930296323065118788) (lf 15100797085)) (node (lf 128106595131529) (lf 9150539918246993887276) (lf 128106595131529) (lf 128106595131529)) (node (lf 13208400242012121219142) (lf 131956428636256) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309873) (lf 7969903241739952013320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 104465953882132) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 864776894657544220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 963875879145439290) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317645164718) (lf 138001058430984) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 109960491499560) (lf 104465013489700) (lf 1204243)) (node (lf 1396180759362289686) (lf 94561892663336) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1794139) (lf 8486403099391829803072) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 1130500274902138922) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 963875879145439243) (lf 1044953872617635888) (lf 14564139145)) (node (lf 6644392003) (lf 100067101294636) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401323098192) (lf 8412679177889687191624) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293449) (lf 1044916486537379848) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 1053959969877868630) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 864791188308705334) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 9150548947436481200212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 855765302456254476) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 104463000174604) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1080987063388209163) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 8412616117599299239990) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 8634058128869695373398) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 855768601662275606) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8855301932278463594524) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 14630469690) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 1130500273425743892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408787) (lf 11543863340) (lf 828759099599880230) (lf 14295408787)) (node (lf 136902151184567) (lf 12885426216) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 8043744292016778559552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056427) (lf 1130534360165761072) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 1080973870792310856) (lf 972891881070067792) (lf 10478020865789331144716)) (node (lf 1026937276696404162) (lf 8412580083304722071596) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7181492323) (lf 9150620998433449492552) (lf 7181492323) (lf 7181492323)) (node (lf 3326231) (lf 747672309632122888) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 936849886958714892) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 85765799608348) (lf 58826892337187) (lf 58826892337187)) (node (lf 1080987069898670280) (lf 8265096208204882935862) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194661) (lf 9150612001129799385178) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695889) (lf 819740897712504843) (lf 1044953870872805398) (lf 1695889)) (node (lf 106114751766673) (lf 126454307012636) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1053959967663112250) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 138001461231642) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 1008906381149601846) (lf 972868784883286054) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 16643981352) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008927827197329564) (lf 9150593972437638709312) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 25636552798) (lf 16846225598) (lf 25636552798) (lf 25636552798))) (node (node (lf 6375596055) (lf 15704342539) (lf 15570812998) (lf 6375596055)) (node (lf 40136939708425) (lf 119858310889516) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474425541) (lf 128657222615126) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309863) (lf 972881982244192264) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 828744804740546580) (lf 13221601413)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 8412724203990356328502) (lf 14698602707) (lf 14698602707)) (node (lf 61030076833839) (lf 9150666049822886068324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 1035913685262712860) (lf 127555698114586) (lf 5435957257)) (node (lf 12282388643) (lf 9150548916650155622428) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 1053968763756265530) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 1130496976098770982) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777815) (lf 136348502523962) (lf 972878686393663536) (lf 1777815)) (node (lf 17248559295) (lf 1035951066443415592) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926708973726) (lf 128656283091016) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293443) (lf 630578719320277000) (lf 3293443) (lf 3293443))) (node (node (lf 1286289) (lf 1080980467862077524) (lf 972891874627551302) (lf 1286289)) (node (lf 972891882211803272) (lf 8412697176895033917484) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 135805726957799) (lf 131956697071716) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424567) (lf 8781587002582412951560) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 127555698065428) (lf 900799099506311300)) (node (lf 3288719403) (lf 963856087936090140) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1035933474257109050) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856716849) (lf 1130522262853320712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 117656804573224) (lf 96761721258020) (lf 5570224147)) (node (lf 101717107957927) (lf 963864884028997672) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 116561118134336) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 1026926274868150283) (lf 114361961480272) (lf 50029725442067)) (node (lf 14161633475) (lf 864785690750566444) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 8265123239698251857992) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 828744803935240200) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1117010363385823243) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576127045770) (lf 981884780365168694) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388489) (lf 8855419056655101018196) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 7674512144379207122956) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 7453232280287582666764) (lf 1106053)) (node (lf 819750800901554310) (lf 1053967666459263076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 9150485880549023481910) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962027) (lf 8634085150467459645526) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774704907278172292) (lf 3383707) (lf 882806692101259286) (lf 774704907278172292)) (node (lf 62125695672361) (lf 7896107269240841109532) (lf 62125695672361) (lf 62125695672361)) (node (lf 999917878962176150) (lf 15704342586) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8892402629997261095088) (lf 1130496975025029142) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10537312389) (lf 1080958476085461003) (lf 882806693175001126) (lf 10537312389)) (node (lf 2039993) (lf 1026926274868150312) (lf 2039993) (lf 2039993)) (node (lf 6510321755) (lf 8634040102376557953088) (lf 6510321755) (lf 6510321755)) (node (lf 892989) (lf 138002266783818) (lf 892989) (lf 892989))) (node (node (lf 10537361557) (lf 14228217940) (lf 127557845844056) (lf 10537361557)) (node (lf 1026937276495052932) (lf 9150449846254446313516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 117661971955796) (lf 15369789603) (lf 15369789603)) (node (lf 3293467) (lf 7674638242969750470664) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 936853185493598220) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 963856087935942684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855446076609906933904) (lf 9150539923744552026166) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 15906726117) (lf 8855491117547673960538) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 864776894657298443) (lf 855777398023864346) (lf 1302663)) (node (lf 864788446912544912) (lf 7896161312436369653788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792317210438565960) (lf 1026940568519524410) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056419) (lf 1130517866014703642) (lf 2056419) (lf 2056419))) (node (node (lf 12282159251) (lf 1080963975187660854) (lf 8191327237512327004198) (lf 12282159251)) (node (lf 864796144030826654) (lf 1035944469373550632) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 8634112159970596012096) (lf 6510338135) (lf 6510338135)) (node (lf 17249018049) (lf 138003608223814) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826975) (lf 16644104312) (lf 127557309022288) (lf 1826975)) (node (lf 48933703852101) (lf 128654404042796) (lf 48933703852101) (lf 48933703852101)) (node (lf 127558718603460) (lf 125358956118106) (lf 127558718603460) (lf 127558718603460)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3539307) (lf 936830091722522644) (lf 188423)) (node (lf 59926672416781) (lf 8855211860285916020764) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 8855464076158700388406) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090831) (lf 9150666053121420951658) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 1080949679992307723) (lf 999903581216423962) (lf 11879456909)) (node (lf 12349489300) (lf 9150566931048665137180) (lf 12349489300) (lf 12349489300)) (node (lf 136903762026697) (lf 1117021358502264890) (lf 136903762026697) (lf 136903762026697)) (node (lf 974935) (lf 138001461329958) (lf 974935) (lf 974935))) (node (node (lf 1220745) (lf 900825487650652224) (lf 7969876242132420296752) (lf 1220745)) (node (lf 17248559281) (lf 1080990361923141672) (lf 17248559281) (lf 17248559281)) (node (lf 1843297) (lf 8043735289215570313288) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 6124985639985762959368) (lf 3482023) (lf 3482023))) (node (node (lf 15100780689) (lf 1117009265149542484) (lf 127557845057606) (lf 15100780689)) (node (lf 8560262142083443753096) (lf 9150566939844758159404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266394278) (lf 136355146301546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 1044957168468213768) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3408249) (lf 7674728321559367811092) (lf 352267)) (node (lf 7449468971) (lf 1053928081825677340) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 13422362682) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527724592) (lf 137998104821772) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013723795) (lf 126452897726504) (lf 12348604452) (lf 12013723795)) (node (lf 105015642841255) (lf 1053936877918584872) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765561280206010400794) (lf 125357211287616) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 206716307144792) (lf 1130534359763107882) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85232590831888008332066826) (lf 1116998270033264704) (lf 130854635896942) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 1008900880973905964) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 8855419050058031251528) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 7674521149379438624776) (lf 3211535) (lf 3211535))) (node (node (lf 1017911383730471075) (lf 1035947770123173978) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1695823) (lf 105565330604086) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 8634085149367948017748) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7969759128750899150860) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 123157516910646) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234498218) (lf 9150621006130030886998) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385055) (lf 3506559) (lf 999900282413105174) (lf 385055)) (node (lf 62126769446929) (lf 8486403079600620503068) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951382) (lf 981901273039798330) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 1130514567211335702) (lf 958563) (lf 958563))) (node (node (lf 14295408773) (lf 864791188308672523) (lf 972878685722574886) (lf 14295408773)) (node (lf 1414163272302936090) (lf 1035937872303685672) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510321693) (lf 8412697187890150195264) (lf 6510321693) (lf 6510321693)) (node (lf 2056429) (lf 138004682702958) (lf 2056429) (lf 2056429))) (node (node (lf 10537312397) (lf 14630469643) (lf 107764890779716) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 8043681230626878980140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 126458065109076) (lf 15772442819) (lf 15772442819)) (node (lf 3178789) (lf 101164197134344) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 909804095509413900) (lf 4630618117)) (node (lf 129204227498147) (lf 1116978477548240924) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 8486466144289054965814) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 8855464099248444571744) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 954848891969896476) (lf 1044928582373425178) (lf 1695903)) (node (lf 1080969475564880016) (lf 8486457122796149047324) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441764553) (lf 1117012562409111610) (lf 119311441764553) (lf 119311441764553)) (node (lf 1859763) (lf 1130534358689366042) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 109960223064122) (lf 104465954062378) (lf 118209782145171)) (node (lf 175926223011888) (lf 1008923970718318632) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087631) (lf 9150639008433912496192) (lf 6376087631) (lf 6376087631)) (node (lf 1157561459784024256) (lf 1130525565817438282) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12819095703) (lf 963886877818667092) (lf 936856480001867844) (lf 12819095703)) (node (lf 119311039013061) (lf 8043735273822407524396) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808365607) (lf 136354072559706) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391789) (lf 936823494653034504) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3342703) (lf 7674593213570546450452) (lf 1237127)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076821) (lf 9150666024534118629430) (lf 51133264076821) (lf 51133264076821)) (node (lf 1080995317913796814) (lf 137997836386312) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940553) (lf 94560953106439) (lf 8781650062872800903194) (lf 14026940553)) (node (lf 1499191) (lf 8855464061865049227292) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 7896107289032050409536) (lf 15101272265) (lf 15101272265)) (node (lf 7986667575) (lf 1130517866820010022) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 12886040640) (lf 127555160555568) (lf 14564139157)) (node (lf 5033730115) (lf 1117024657037197352) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 8634031099575349706824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 666607516339306504) (lf 3178761) (lf 3178761))) (node (node (lf 1843393) (lf 1008923973335646294) (lf 1044953874765119568) (lf 1843393)) (node (lf 12175328519692063694858) (lf 9150620983040286703660) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1108016365720846502) (lf 8412679184486756958292) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1400971) (lf 3506553) (lf 936830091722801172) (lf 1400971)) (node (lf 12819243183) (lf 105563585773596) (lf 12819243183) (lf 12819243183)) (node (lf 990909030104334484) (lf 1008916274136809530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 1130500272888872972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 107764890763300) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1035927976698888232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 136352327729216) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 138001461411888) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043492070650799079562) (lf 963880280480464968) (lf 999906881764573252) (lf 8043492070650799079562)) (node (lf 97926681115941660810297348) (lf 1080958476085575724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 8634085142770878251080) (lf 15101272273) (lf 15101272273)) (node (lf 3326223) (lf 693629114103578632) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 1080983764853276683) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 8486367065097252634678) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 8634103163766457532500) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 6272586616372495335436) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p34340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9e75385c51d654c963ba87b7014a05cc11d5323a4221cba990c6c5252a484638d921111294c7e8fe8838a57f16a435692bf10711ea603b805903d64c2411b87a9263b22143dc52f7a5ee1eaa98dc05926114c66064825505454c5e3878645199d4c1e2069306a5e310142048f328ea31e9c3d787430ea21d7c3fd92f0a62b1d24989c779014939b673682730e224bac7548eed1de2398c204866f1c6633440b99311814a1dd43bc87430e921d7c3fb92f1a5e201aa987c8730fed4c360df929f066a0ce419d82df054e1f0c3a187750f4e0294108930e9ca301dc13987110e1e4c341ff866f1ca238cc668823105461f0c3a187750f4e0294984930f82e63a9a986c7111dbe3cd498484090f5e1d443fd83a1074a0d8c2418f3b08261552985d2b51e354c260f5820ea60f01ec388870f07e14c161b1848d074d4c0e94e8285260300a412452fb80b21c3c10692af03ca3b9c97ac28504914ab6302836309de0f8294fc07d25590a9694f92d9257a4bec1528ee89d03039c07692c51d510a969808f1f253e4bec96c8289036a0cd419c82df05f20a947404bd9a5ea0292152ce9b00c24c0c0d580ed00ae0324127833b04ee01dc9828bd901860fdc1524bd98e3e1c7438880af01c6078434c8f190aa219bc78d8bd50a6a2f62982c70f010224543028f16a6071aec75692cf032e0b5a980d2fb1df54bfe04092fd881a030a97dc289258d1d363a680a49a7b21cc3c54d398e1e34f43268d38a5f31e2c97bc8730ef11d363a6877a854b029478a87750ef21d0c3a487c30f160a9409a866f091a3c642078f1aa5eb1df415287c78ea21f1a749d2f31d7606bc74952f3835606b475152f180120e82975c07500ee3aa2736c0d1019a39b23c3c8830f0d4a7e94f828900c21aec9758216a5df0294953d2a70ebd4bb62468134a53f1aec94f92eb85e20b52974c2310c9a2c1a57bc70f15ee193457a529f80361c7c144807b25d2099494f8092a5d31c3c0f68248a5cf16f41d352e586920bc4198478d85be0cec96e474d8e9a1e3409752e384e2016405292ab0ef20cec3a483310f560b7c10652c3a5861e9a970c1ab025d4b7e0cc92cea5bb0a84926820ca5b7220c3d34793910a1e4a96cc71f04d54b5e44187f2a5ab22143bb52d3836a09fc968c34d06694b3e38892cd80fa0602951c6bb0d5e017c030830125454b2e05582b6a5931d0c3af8066a58f06d41a58334a58b06ec94e47ad8f1a21743d652c391061d7a960c8850f053c7e96083131e3d4b0619883091e3d4afe44b886aa57b1c3c95bc07f256d4aee3a887ae909f222c42752b98f5e02943a8877ca55b1c4495652b7850a091295ac2f325670d2c19852b180fa4ab204ec09f013a4abe0f5820ca55b03d40c252ab85424aa605287c3254f220c3ba52a5880e3ce2951c0b701720ce2950c4c909314a7e05580ad0671219e44e86750eaf1d5c43351ff8d9a1cb48ff91e8a433012c90c529d8e22480603e818486671b349004331866602f419847d18e1e0a3433480bf06691d6e3ad87d083e3130438441ef83de07c4361529b8bd61c123acc75910fd4a663f08340a52f04f4180419182e2064294ac6cd0e5d49b693687d28eab21e43aa87e5067d4a4e07181e2a5231b6c1cd8490a51f0b2416b528d8dca0c2c384430f8dca1cdc1878708a5171fa41a0526b8e6649aa3aec75d0fc14a262b086c9087a20cc4098466a50f1b643975285888e49e2941c34105ce4a063f087cb912e1f2a93fc1c3066d49f618b82d6a4f7111c26192798a5a49de08d847aa4eb030419b52738626048416b52718dc6133c39b83150e1121be43786ac902721ec409526f904a20dc3ed481f912e207a936c89710e949ae2f38704a4d3038415b52678be61c12932c7550f9e0b9a931c80f102f225c40b5261850a090292fc4d30e6a1c12339c72b0ce6225444b8860a4bb47a492dc55f087321e443d8832885f10bc0578438a4b316cc3938478a4af1b6417252558d92129421e8464a4a700640158390a4a31cd4386524f854649363d388830f85492e05580af0aa10006004800500020fec1d88489073e04c4924c7f9248f21743c65245836e1542921c0b5017600ba920c71b107a21ec446523f8dc6152a91ec417018548ee35886bd093148e62079237836e153291ac7370e1948ce370870aa46302a405b81e2a45f1374386522d881e10da915c0bd03c548a602e80dd00dd489e02e83c700dd48960708351057d488e21192218fe6220c402521f8502199a90ac6af0932485224ec49d0d66125a90ec5830af61ca290dc5710ad21ca290ac70f195d153e04083692429152e2a780bf0a95486602e80df078601ba90bc1b70ae6103c2a85215881a0fb2909c71b067e222444587e2a423225c443520f850e0912906c1ed0481482e36286f30b52482643b883b911620ea903c71b0f8221a444752058a2e13ca901c6c50d9a177c32092018de61cb48ffc87523fb225c44a51fb8e6a0c446fcc4e10e1137966f28df9094e38626f2c4ab096237928fcc6c50da61bd2639cc7306460cac53c4c73951e0c9c63951f786560cb45ca51f5951e0ca452b51f38896113401751f1858a0c8c18d51ef888613c28f6d1ed095612b467151ed99be12d468851eba3d6302425a8c3aa3d712ac2568c0c8453082411451e98d8a1bc28f3c41f1b91) (ReplayFast.packedGroup 6 0xc1410842e3a71a4e5417182231d910b8e9ca938d268e04ac05e81b727220b8c02a8f130e9e0d9c7988d391dfe033419e4d39817e1c3c05e86650cd21adc35787978cfe176a1b3c1b11d5e01d49a381a9017a0154388870f04f2102c69c8eff06ce083c3d7882d0efa1fec0528797018e3c9474184ef26e2348c3028eea9a7309e402a80cd014a1dd43bc888310e61f0c3d582a7041e19ac32185bd1a711d3e0d88eaf00ea4d1c0d480bd0162015438783511dfe0334138833d1e62102c955824b048a3bac1268ec8867b09c405f80bd0e1e19a433285bd0cd6083c182d24d054d0b8e09581b1017a06dc171932f1d5d0b8e9c6812b017a0b8c111932f1d910b8e05e812b27224e3405f80b10e221aec357870f272a0c1417182751dd6092401683f527263c92171cafb05c60b849a380ed00aa1d3c10787af105a1fec3cb8f25080613bc19e4797817e02c4388870f07ea3c8c1ad848d080e0e9a3a7c0bf017a1c3c2de86691e620d9e2e28f2286cb049c23f433d9cb201d40d480550efa1d3c3cb80a502ee03340c3832b27120cf400a87e306ca0d9c436c88b10da1ab29cac12b017a4cba9c9c4ef16494e469978f2aa71f1a3c15f538d825602f49978ed6a7170154111803700cd4bbe977806ca71302ac0588031006602447415347817a02c438781e503d64d1a9c3c4830aae152a9c2c5bd0cd14e0e1378efea5cf02fc05e80b701621c443878f2507ea3c8c016835b091a4b9c10f5381875e0e829bfc5bd04314df605f80bd0e1e174433452a588164a929bdc3f11e494de612582b6a6ef09fc98647959a7a1e5296ac015014a4b543a253758cfe48929b9c7df0ff94dc603d870f04be09129b7c2810d254db629f8106a6d701fc90a536981ae0ada9b3c0ed025d4d9628b84430a6613ca9b1c1bb26c309fc19a534983760c1269fc6c51a7d1bd61948295068d06069a4807d0dea1c4435d81b10302065c18482d6a6bf0c8c19f535d8e3e1c3c135826926b309ec12452158e1e48529abc8990fab222c3ea53498dea0c2475652a7a5a63aaa950d3550fc948560f682830491345e13e821699871bcc65dc71b10ee222c4444caf814a4a9c03448798d0619923acc75910291f4e21c85608deb1f4c388870f0dea32ec35c92b326a23964095831719ae34fc43a8897112a4a54298853d0a6a32bc90a84c919851bd638786f51a2e21e46004d3f8d9a1bca68bc6f510f20cc478993510256396436c870f062e34fc68b8531252a4d6444a4d178e221c3c69186af0d723cac29e85351a2e4a8469648e18d7623825f0cbe11da1317618982d498832264410c88b104121e618987d38d764d2478946f586760c8c19893511cb204ac78986f5058a0c743e987dd112e1fb443a88a110f20c5c6204c49853a0cfa620d2870e1e1c4471c86af0d7214c429e85351c424a8472348798da61bca37ac70f0e22312419d833126a204ac72c83230d5e1ae49ab8c5d0d9a0d043f287eb10f61fb443c88a10dea4a5425085310a7a1264620535b9a7a1eea9acc89710ea1bca9abc33b06620c5c789529997b21f4c44b9298a6ab21ec43c53538efa02929a8ceaf253e3a729a7c10105ad3a6e74d934da53e3ab2408c88b10214d2e08c82d6a6930b5c9818eaca68f0924775534586923ab23aec33f0eba1f4a9a1c66b0cc14d0636b85370e5d4b1603e870f25894c360dd8338a58b091c1228029017a4a7294fc1b9253d3b1e03e8711006600d47418e9101e606740c14bd9858a0c7257bc70f051a104433e86648f07225c44a92948a7f1e0c442876083c30a3c35b86af03c23c7c152853f0bbe2bda470d30305ad237e75486051d6914fe14781e1054a4acc76a82211d8d078695986bb0d5e0a340da833917b20c040f08ed5044a052c73341e1a57a06d435786bb051a0ce49598bd906024a7c97592ed066a0cec95187110e1e2b9c57888e111be4b143348665018616f433580c503aa07849868a2d0aa214fc0b88ebaa58b0fdc20a8411082e150495580d11e863cec2778eb68a8305cc2a08eba97b30a340da833925664a8c95e870f05f24d043308669043219ac1fb8411082e00a496292eb1d260ce417c833506763a6c02b8ee91e3209bc0688bd8a683174478e533f8822030a976c26f04e23b3a740c0571de63bb474081af25d94ce62038edaa66306fc1798338a60703cc96252e38e1e1984334866b07ee2f62927c28d04e2016438781eb25c60fdc33486650b7a19ac92793088f6f220c3db52b386124aca3a4c5fd0bad1d0e02c8273014a1de43a487ab0eea1d0c3e19309255e0b7c198833b0c8e0a9a97bc07f050a1c3c12282490496079497152b5a5ee4aba74ac8730ec5398602c822526612f8695a82a52606398478f871f0e3a1c443878e95267206a40d581af1d4e3b8c963807d253a4b7c90b80c1050a00ac96c8e790d323b7c76783f5049e19bc76e860517c14c0e387807100ea01dc7538ecf03764c0a99cc2a51d2a4ce402b8f1f267e09cc05287790e921e2c1a5833105be04ba99fc4091db54cf602b80a525f204d2730c0cd02c2398299cc0e701da4ce299dc8970fa54ce69628ea6a66f02fc19c53358e221c3c999c08107e134e63878d370c8e34e2998c03500cd4cbe35d86af036a4b1c1808338a65b3b742e28f32a65722143b652a9a5520a8a994c2df255d)) (q (ReplayFast.packedGroup 6 0xa8617180550e1e01fc90a8285257a3b8c1248339066a092c13c81e505be0cec7668223041a1e9c44187c305424e920b7c16f00290cf673a83df067a031c0678ef7268d0cf672c8e75067a0f7c752827701024a940d6807500aa1c4438780a50ef221cc3fb8f21054a3c8c97383f11e4d3c8673a92a500ea06b472c833d07be3a9413b8055014a1de443987f705c609f49d393cd1e4e4b9478c4ed9815e0afa1efc33d277e0f7c06680c7019e4d1c13f93ba87bf39d419e8e59277e3a9404087110e1e03041fa836906b609b495281ad00ea0154052877910e61fdc1ef827f279e3b642e28be087bf39d475280551e463b5c1ef8f20a77f0cf49df80cd018e033c9a392d327754efe72c8e751d4a09dc19e92a5035a01d402a80a50ef221cc9e393bf279d2f865f08ed4a77f1eac3fb80810e221c3c97393bf07e310341f853cf9d4a3c8c76d93bd1e054f1e73a92a500ea06b472c8ea504ee0154052877910e61eac3fb833d05c64e9c9e393cd85c64b9c9e5cf23066a4f261a48f14a78f4efc79a53c585c64c5676b931506694f0e16f8338a74f0204388870f274d4efe13b82e300aa3b7c79381eb0b8a0ce416f8212a74f103407293a707e94b9e02a83b301021c44387853d073e0d6c1f94e599cea39649b58eeb1def4b4c1524e599cea3a9419e8081254a06b403a87110e1e3bdc72c80c104da0a1413d83f51e463b5c77f83690b8a033411292e71e41396677b8e5906794c561a48ed49cb31c4438780811cb13bde19e8e75254a06b403a80551dee3b3c7758279277e4e5c98a93c2a77f0cf404087110e1e4efa9e1c78b05c60ce416f8e811d2e4cc477453bf81820fc29ddce7f260e3c1a9cbc08105c61c3c06280cd018e033c9cb82490042030c2068f0726e23a229d6c033010d3966124802d07e50cf62778e75254a06b403a8f41067a4eb47778f25051209fc72c93bea75b0cf427793ba9cb303349d6433d9cea13bc7a08e591dde09dc95281ad00ea015419e80a5019a3c149e0d2d31e490cf673a84ef1e8239647778277035a0b8c02a877910e61e2c3d58f2506720cd416f93b9067a3b7272cce7509de3d0495281ad00ea396406680c71e0a4dc474353bf9dba3c149dec2250e854eee1428f249cb3015403f8e58a773015495782251e2e0d247824e59a42a3b7413c8ecb014a088c01b8e58a76f105499a524d844a0a9c92692aea7670fe402a836327654ed602a93b387660e829d8d2af0f4e1d449d5c8830b7a1f0c9d58660a6cf0d2478d4f01814a1dd444193b0867b0be49b3833c9db3015420393151db139fe06680c71cfd3b6602a87f70f560e841d78ed91e0207ac112820e860b0c1405253b1900a1092973c3af25cd4ebe1128366a75b4b4c782539f8e1e01fc12480210e3e1c3c03f8245273e030a73ace75275a0a3479553ad9e564b1c78d53ab8cd60a9a9d3c023018539d6388870f1cea4e9a9d4c24d03c14e9e2778f25051a4b1c78b53a5a5a63c329d1d3331e494e8620886b70d5e1c3c1468af7067219a417c85daa73f0364135539d80fe1c3c1438249005a1c4420a83f4a733104435b86af0e1e01fc90a82870cca19a433e85da9ceb020420a83f0860b1de474a806a85c71c3c05e80bf03620c1406680c7019e0b8c7558e751d6e4c1c43c939885c706d41718f22a6ff1c3c3328f030d063cd269cc57f08610b8e0db81b503660c1406780c705c64dac69c939d1dd63cc635c86af093e1c443878f2b1d3a3cc47938e83091a4c1c9bf8e0ea73b06dc0da8305019e031c9a34e8b9d164c1c7a153479e563c9c74184ef268d4e5e7798e7b1de213bc9838eee9e8f4b947744ea38efe0292182c305036a3c8a19ecea309de3a7a182c1b105c64dac97581a900aa0cf47a383051d7e3aa49ce827701494dfe3028f24860b0c1419e82e326d61c44357870f0d7206d40db93971dd63cc49bf8e9d093e1234792860509de383a956ceeb04ee3cc2182cf47067a06c4171936b25d606a402a812b037e0c147758f3104ee02943bb888510024dfc9568f24a6ff06c4171936b25d63d1c0d48055067a3cc47758277014a02fc05e80b701621c4438783f526fe0da4790539d9e8e0cf417181b1017e02f405b80b10e221c3c9cc83f526fe0da4758539b891a3a7a9ccc2e326d606c446fc18111be3afa9c8c60507c14dfe3bc88730fee0d6c0168055075e4dfc1d0537d85be085a7a3c33d08123a9678f8f30867b0cf405f80bd01621c4438786650d063a9420083fb07e23cea752c33d05c606c47528eaf25ca3ab2752c33d017e1c3c05e86650d0619a42de82e326fa06a47978f45037e070c1d98ea527223d1a9cbc1b7036a3caa9cad2e51e354e460769390a7273a54404539180aa1234098924907494c4699a8f32a5cf0154988433d867a34e6171937d036a3cba19ec1b105c64dac97581a900aa0a9496481b71d5e3cc47758f2b03664b9c74e80a501da1ddc69c88850c0a13bc19e52e7881610240db8f369a7306a469c80a50ef221cc3fb92e705be3c8c9c6c48d26794bc69788f3908023d02182c3051e554e269b58eeaa7031dd40525347a60e3c92964d3831dd54ae69758ea903d60d9a72cd2c90ee934e62038f228e9f3cc413c8ed687bf17149c042e383660b8a1b3d2b9041d0b8e17180bd265e3a7219ec80107bd0c160e08e9c8423) (ReplayFast.packedGroup 6 0x1f223bfc6b70d5e1c3c13686650cd2176c33e8edf04e23c1a11cc16f190a0a8438882e300c61554241855100aa1adc357870f04720ed43bf828d066a1994334833b0cd616f42ed867d16063b7c78383a7044a1f263fe82a70fbe1f22581c35b06c6225479d477f9e4e15b4794423982de3214150871105c6018c2aa848300ea015411c80a50eea1de444188730ebe1fdc1cf835b00120d8c44a806b1e0a089476e423985421c440b98f2104720a342e1d2171e4d08e635b86af0e1e199433485db0bd219f458182251dbd05be642871105420b8c03185510aae1554241807500aa0fec1d9816f26d608e475282a51dd63bfc13b866f084e202440588730fbe1fdc3bf83a5014a05cc77b423985162d5a0b7c3b307f6321438882a105c6018c2a885570aaa120c03a8055199e3a9473685c302e6029411c816e8b871abc35b85df1cee170a667c3b307f601545ab826d051a0a1c7758ed71dfe07ac1128ccf073e0d6c1b188951e49333e38787f30ff6220c41688050f5e109c107866b0b7a197a642c2a1190a2d52664c2f90671321603193352782015403182a10e220b8c2aa84830aa2155c1d983fb06c6488c1cf4b5b900a108a5abc3fb0e1e1994334866b07d716f41f54b558e22485c9698f268de3102438882e30aaa120c2a880550de20d6c1b18895265a3b341d248958e221c3c3dcc08107e91d0e95180c28de3102438882e30aaa120c2a88055073e0e9c1da85c51ce9170e204931707d70e94910842682df1024388870f0ef221cc3fb839f074a0d6c1f5932c80c70a8435b86af0e3a1c7c387840f082e3a940318f231e7a05bc7818699054a19bc76d85df044a0f7e5ab864d16b505be17180c12796018e15084171d4a103c35b86af0e3a1c7c38780631e4e05bc7838699054a3b7c2ef85c5044a2d543228b5682df0b8c06082a1081e018c793833506923c62031c2a1082e3a94209840f07ee01d402a871d0e3e1c3c1d9806304ee05bc34c83df054a3c9477f86050cde33540b98f0087bf0a8420b840f0e3a1c7c0b786991d4a018c13b83b308260fdc03a816b00aa1adc357870f0bbe0f7c3028239014a05cc668864719a90f7e17180551e0a3b7499682251ca108e63bc88730fee1dd4441880507660154388836327660e7c2e284831da2152c3378eca82df0a84209816f04723c949728f1684730f7c0b782a1082e3a9403182770766103c1fb80af018202ec298807500aa1c7438f870f06c618146428239199e170c3238cd50d2617bc2f98cc90432335c36381e5252a08ec99288950f76220c44b8873100a21d43fb84270de212ac1cf42398e1e0ecc64286b70d5e16f42ea93b30bd21fd415d888504961ee411c43df8542104c9e083f700ea0a8420b8ea500c609dc02a8173014a1de443987f70eea220c40283b30e220d8c3a1416f8542018c20980c105c605bc1ef8f25066a0d2478b43df8542105c35786b70bbe3a9406082e30e1e181466785c5262905be15084171d4a018c13b841307ee030403a82e300aa05cc052877910e61fdc3d593c503d617149d9821327863c92031c2a1082e05bc031936b054a3baa031c2a1082e103c38e871f02de1a641d98ea508260fdc06080b502d61adc357870f0bbe018c122824b07be05cc6688e778b8a3bdc7684cd1a62e33421efce6d00ea01541ef8f051dba089433792a89cdb09cc13c8ed080c701540318ee71d9e08942e28e6c82df05bc9b58f471dd505be15084171d4a1adc35785df02de1c3c403cc970c9a32520b7c2a107ee030403a82e302e605c473b880702de3964775833506923ba20b7c2a1082e3a9420983f71cf605bc73c4e778542105c752841307ee3bbc76e816f84f205ba403c03306c602143b7876d10e622143fb88071ced3cf62078f349e67018413e80c29e431c4490b8f068f2f1adc357870f0f2d3a2e1458e8b0cc93b861dc84228d071c3c33286830cfe3d12766c3b507663cf42b68f3a9d97155c2134e8b8cd2174434e4e8591321caa3cbc2810cca1e5c3344e7780aa1c441d9839f270e108a3a1d3b3073e120c2a585570c8e109a1efc07500aa02943bc88730fee0b8c388836307be3b443a180c10aaa1544241839f076a0ecc73acee10ada3b7a3a1c07f0eea220c3cf870f048a092412581e51d8200dc11381fc87bf0d8c03f8055014a1de443987f705c61c4438785c527660e9c24185550182103c1248f0703ca4eba0b7c07f00ea0154052870f04f639641228249049607940b783de8a83038406143df8eea220c3b58075275a3a120b7c07500aa02943bb88850e8a1dd4441876b07be00dc2a08edd1cf20d8c0b7454180aa1714111836687bf1ddc44287450eea220c3b5807500aa3b2c73b8363006605be0b78082867b0cf47998eed07f24e6479a433d88020fec77793991e750a8673a833d0a823cdc1508e8b1e560f7c98592f287bf3d243a18277081201d402a81eb07be171476683669d17031c0678e8a9def1c7438f870f083619bc34c864d19a90a8673a833d1e923bcc77b82a11e553bde19e8ef30a8203349cb827b1e193b361128f0c8a830cf42a080cd1e1a4b4c7954e5984f64dc22a0ce75067a3d2479f84051e560a8477986050a821d0e77193950549150673a833d1e920a84779807502d61c3c1ef8f0d044a1d0c2a08b0887bf0b8c13f93670669))) (q (q (ReplayFast.packedGroup 6 0x1ae43b1833506720cec16f82f105f2127c3f987c504de2d5c707823319511f161d9823900ea0154052877910e61fdc3c58cb516ae3c6c3e2939a96af3c342468e988fe73bcc7778e9706c63a04246878f26e60e7a3b1c415082e03041d9823900ea01543878763270602943ba89f7110616f440286610cd6109c795877910e61fdc1d980551e4a0d8c29b839e8ec74e24154c3b3083608e403186b70d5e1c7438f82a90d32177c3b18ea516aa19bc3f98efe96ab1c443878e370c9a38ca3f9c0551da23b1464285c504461d423b1c74f1cda3c7a154c0c1076608e417180550e1e105c154809f035a27e47718f0d066a0ce4112833b05be0c149d88ef2860b030405a870f049209140f2824b25b90aa620b80c1047201d41718055060a0ce416f82a91dc63c341128271014a4ad473a42a984720aa4116876325da09d4768476385520b8c060830506720b7c19a833b082a0ecc11c807500aa02943bc88730fee1eac3b187c527723b723e2c07500aa02943bc88730fee1ddc44288010eea220c40283b300c61c3c1b193b307c20e7c2de84830cc24b8c3358231084e155c5ab4763818201547828363073e3bec24693311d310aa606082e3060a0cd419d8415016a0ecc11c807500aa1c3c5aa8249048a07941258e751cf209c476e8ec1006e089c035875f0ec6220c43987f30f8a4ecc15485bd268539e611c807500aa3b447828ec506c600dc111806b0ebe220c3f98741073e0054246848501d63a6478581491d1d39d638780c1016a0ecc171833506762d54122824b082a0154052877910e61fdc3d58c8525c64aac2de822527663b72642c2e301820ce416f80b51da23b1411192fa96ab01543878ee71d9e09c411280a5190a4eac3ba4305876608e403a80551dae3bfc7648271044a00dc18246838cd6109211cc06305c61c44387828f0472018413e868307ee1ff473a937f1d4a10145aa80e5018619444fe4e758ffa0fdc13e840116aa4e9c43c92f096ab4cd479d47fd87ee0fec1fc93108d071ff434192d316aa27e2341d2d30d063c8a4d0c4111e691a0e96987fd047209f49b5806300ea0b8c02a89a10d0639d273bc41708223d0a4d0c7fd047209f49b5806300ea0b8c02a89a11ceb4ab40528777110a20047758f271d4a4e9c72c8f249343104479347fd8ffa08e413e806100c60b8c38880e11342030a3fed2d30ff939661b19390996b0e7c0088363026a3a7a5abc711196a14dc65447fd9e4608e4031807505c601541d987fd035627e474e84131e4a0d8c1ed880310e61fdc5ab47fd84724dac3fe92ad00c601d402a80a51cb21ddc44288011e56104c792836307b539661d987fd0472018c03a82e300aa02943bc88730fee3a9472c8b5796ae3c4a72cc5310e221abc38786b9093e3a742468e0f0c9a0e925abc27d00c20bd468b821d005216f40a08483074927e60d68f2a8ffb3c4c057823904fa0d443fe82be93ef1de443987f727663c923cbc6c5066508e696982391e4e039403182e30f2e21e47918ea51dae1c4435b86af0e1e17142ef89f713f238c465c80c30c8a09ec7198eeb055a08c45e848798e1e0a0443c479784723c9c76b80630e221adc357870f08223c8c2ef8ea50b8a38c43228e330d1e3cba150c71107ee1c3c99992f084730a841fb83fb07fe08e479c42a19dae1e5c03182e30e220a842aa85510472120c2ab8ea51e461c4435b86af0e1e0ecc5ab85c50bbe1fcc71888830c8a201421342a180c601d420b84131e463a9479285c506c60a849d94e518fea3356442880099a301fc13d80c296af01541d98b56990b0154052877511061d7c035800706cd2c0e15980c28f2f3c8c031807500aa1c4435b86af0e1e0fec1d98b030f2e1d3c2ef8f2b1dae3a940d685c5014a38c43ba87790c8a220c43988050fee109c29b8b57873e0e941ad8363112a4cb47a04b0387660fec031807500aa1c4435b86af0e1e3cac76b81ad16063a943a785df0b8a029471887750ef219144418873100a1fdc213853707492c0e06083fb00c601d438784151e4a0d8c15093b30b7a19843fec67f1e5d0a863fa888510020f6a0b7ce831cb23baa004c0550011018e1508063019a033c2e192d31e41018e031816f0e220a8490b8f348de31c4490b406382de018c3788b0316ae0a943fe4b57a5a61ff2581c41b05c61c7438f870f051619943348f230ba20cd49e4869c8de305bc3788ea50ffa4b4c1efc41b0e3a1c7c34c86b70d5e1c3c76d8f030bbe089433783de8ffb05bc79147c9814a4be409846f182de018c11c86f11e061dfe1388eda8de3018c11c816f1e46084617180550e1e0a3419a83390cca19a419d82df0cd616f47818edb044a084211cc70f0502199433f92d31e5d05be1508063190a05bc11c86f1054a170a004c06900120e7a378c71105420b8c2a885550d5e1c7438f870f0d720a2c33286690ba21a742b6849b27423cba11cc16f190a018c150807500aa1c4411c8ea508121bc473687f710e61de40528173242e1abc35b85df0e3a1c7c76f86990b8a33422e1c7110b8508e60b78c850e220a8417180630aa21dfc11c84010f924cd476647c980c632140b7877f04721004150871105c61554241870f0f9202cc146937a8f931dfc17180550d6e1abc38786650cd219ac2de85db0cfa3c9c76f8f0716060cd411283a30676) (ReplayFast.packedGroup 6 0xaa40328333067a0a1414682a11e3e0154052877511061d7c0b78605277a3b7219ed29f265e0192199c2a900c63aac75a8ea70666100c1fc8ebb0de23ada199c22500c63ad403c806505c6015405292f70ef208cc7548873051a1eac99483388553019403182e30d761abc13f833506720d249a6830080cb018c17187110e1e3abc03e8185005601941f98f2480cb018c9a88eaf0e2201f4171818501ce007c01480650472060403c82a91dae4dac77592c90c0a3a94145833d066606bc79583df882e485c3f9433380aa0ccc052433d88023c8a199c0550ef221cc3c5937d025d0aa603c80631d5e1c4403e82e3030a03cc74892cf030e019411c8ec71dfe39843b088850eda4b7c0428e82854f1c3c03182e300aa10549ce889500560da494e8eb11d563acc75392eb1d5200e41d780cd044a01ac3af88830eea1e9c052930907f616f475b865f0cfa3af2150cf051dce1814787423985c64b7c73f416f8e2201f4171818501e63b9c7468e611d9d0196031818105c60154388870f02de3abc9a88ea500fa0614763802b00ca01dc13b86051e4a0fd479183f7081a104c11c8f271e560ecc0d78cae80cb019413d8eea8467018c46f416f80c60b8c388828102de08e47578f2700fa061400f854100c64d447578ec700aa0fdc20a84171e4a3cac7918363046508e603182e3018e033c74492df1d6d08ce1d9848d00d20e7c108d2d70ebd05be208887880cb018c17187110e1e3abc775807d00c9028e03182e30e221c3c75a8eef00cb4c040c2406385c6018c05180c5019a033c032816f1cfe3c1c03d821106663c0a108c28d08224b1c3a1416fa5a6019605180cd1dfe05bc17180630146033c1088f270e221c3c119827d274e3a947928605169601d403180a3013605bc1088ea5019e0b8c119827d1e46031c79393a71e4a396440188730fee170c79883631e560154032839f029e1214794423382de018c05180c7019e08447938e831d4a4c1c79286051dae3a9438886b70d5e1c3c2ef8f230b8a38c20b7c0a3019a3bfc05180c702dd084605180cd0422104443c8efe8423028c0678f2681470a8419e823307ee084411c82e30e1e0a3419a83390cca0cec16f866b054e0aa457b93b70eee028c37883df07d64ce477143eb80aa49321efcf0508063c32154c239042208cc19e82a70e1e0fdc050806300ea1c4478387f31dbe08949278b0504622d2a153c3f705c60a9c15483df276e3bbc20186f11de50cf6791823307ee1c44387840127450a86150823285534e7419e42a79e0e3b9c143939e846708e403182a907d60a9c78f82a504661c4435b86af0e1e2d2c32685df16910c1602a822506090f7e778828507e10a9e1f582a9042208e4171828d06720f7c13782a70e9e2bdc3b1877785e23c723b1c3eb051a08e410882e306720aa41ef826f054e1d3c57b8ee48e9f0b7c03a8edf05f21fcc75089a11cee03b40d5938c854f0aa41ef826f05c60fac146833905be0cd419d821100ea01543878225255e1ebc3d3882d11061df43e180a5054e06b43358e770cc90f7e17183eb051a0aa4108823907e2104457b83df1de90fc6171833905be0cd419d80550e1e3bc403f9215257a092476f824b03ca089413892dc87d73c8c3e2874f04221d8c03a805504720fac9b592c9014a1ddc442880100c61c443878f271d4a3964792808107e11f169c483ea8e9f08441f5870f05163c9c20886690ba23cba1f5cf2304221d8c03a805507d61d3c052877910e61eac15487c51dae3a9411285c526111f1635783eb0d6e177c3a782110ec60aa4031807500aa1c443878ed71dd63a94112807f0b8a38c41b381e50c8a091c12592a88eff0f0421943eb84220fac3b1c5c313f10fae3b183eb04724e0c154807500aa029476b877910e61eac20880550e1e089498485bd0cbe19f4797476387d64e6477543eb84223c9a154c23905524acc77d43df850a4e7a199c2a51da23c3c38886b70d5e17142ef8b4904463b12108c7fd042108ce1128be0842308cc11c821106660a941ef8f1e842308cc1718333051a0ce410882f11e29084611c8f0307d61dfc10843eb85c60a3419c82df00ea015420b8edb1e6e089413881ad25ee029495a8eec86673c8c119c41b0472018c38886b70d5e1c7438f870f06661a6411982a51e3e177c3e28b551da217143228e308467106c11c871d0e3e0ccc34c82330766018c17180550e223bfc3b189f91d4a15542a8866f0f8a120c2ab83ea8ec70ccc402936b255a08e43b18efe900b106c11c871d0e3e0ccc34c80630d6e1abc2ef8ea51dfe1f163378b54866708cc1d9841b0472018c388871d0e3e1c3c32087c5051a1994334869d0bd217842f38d711af21b1c19947c58472106c11987f305c61c443e289f90aaa15442418557199d1fce38e871f0e1e3a2a3e2c3b3047201d402a87c5270602943ba88830ebe0aa476b822500d91f1615487c504e23b5a3e2c23300ea015438780a51dd64e74143938513ed0aa611c8efe8467106c11c80630e221c7438f870f05524dac11982a50d323bfc3e289f91d4a3bac209866f1e4a181471b47c584720aa49b58233054a3bfc9568763876601d402a80a50eea220c4028ea50cde1092119c2a901820b8c20b823313f233249794233882a105c154936b01820ecc11c806305c6015438886af0e1e)) (q (ReplayFast.packedGroup 6 0xa840bb48df8ec24cac04247ad81d6041a109c1310f5a084a3a5c131248e1d2a44bc89301aa10ca449c68b0d0a1ca2448c0ad01560cd20d2c0d9034a0242447d33b0f2122360168392911704c43c387809113123409a488788c20422442c28d0ccd220e0da832e90f707ac96d820d10f30b7c1974873833e035404848718c720992437c7eb0e3521ae215869c90d318bc3d3485f808e217606a809290b33a54036485381b2024a426c71b0fd60d02424c36d06d61b0a423c28d066d21163d588190abd0c0e071843085fb0bf435a830286cf01641b3475180b61d4241fc0cf1dc120f62019304906f0fec9da483580e64eb23d4c2750f5101ae02a806a80cf0154033406980aa01a2036c05500d916ae36385aa82eb01d40ba420d80b20832043c073010d02260398088846f01dc11b417780ea05da1d1c05b07450e8602d83a0810701cc04143dd80f20f721cfc05b073d0e9e02d83a6874b016c1d2421380b2084a107c059041d04d602b81348263015c098413380ae04ca097c057025d0f6e03c83da810b01cc042446b8d9211aa234c6c908d1119e3648466847701dc11d43e180f20f82379c6c50de51bde36286f688cb1b24232482fa3ee47d22d6c6c70b59169e36385a68b531b1c2d4482d90f621ba415c87b108d1f3e43d87ce904b21ec41e47a791161e9a3dfc88b0f7d1d1e43987468f4721cc3d1478590e61e1240ec88327011d0644187408fff220c42c47ed91061ffa3f5c7ed0fd51f763f687dc8f6b1fb43da479d8fda1e7240cc8371069205641b8824901b20dc40c480b906e20523cdc8370f3520164348852900321a442447fd90d220fa3a9c8970ea51fde44b884c8fbf225c42244458fbe11123f9c7df10bd1fc63ef882e8fdf1f7c40547c58fbe1fc23d2c82d0f491f0e42e882a8f83217440e4745910a1d123d7c8850fdd1e8644287a08e37224c38d47ab91221c6a3d3c8890e351e46443871a8f1b223c38d478b911a1c6a356c8710d591d4e43586ac888b203422240158ea600523a5c74b00291d1e3a380148e8b1d1400a47418e8200523bec0ed00ae4b823bdc0611a2d07c637181f08ef301fc93047778e66499a1f6c08107d9025e03d8096812701ec049421780c2085a1f7c08107dd0fce04083f28c3f1c3c30f421f80c2087a10dc061043508660308218843b018410e424980fe0922120c07f0481090e03f8242848b01fc122477580fe4832123c07f048d1436388850c8c471c3c311450f8e22143a288c7110a21142e388850a8283017c0a0409180f60242047c07b011d025603d80948c431c3c31046258e1e189230ec70f0c3901be02e806e82ff01f40bf417d80fa05f20c1c07d0305144e3888512847301fc11c476d8dc249aa3b1c0631ce11d3e0318e6e8e87018c73546f180c63992328c0631cc5170e0318e5e8a83018c72e43f580c6396a1f8c59f005d0fae066936d1cc10f7e43487c0867b033473040a580f60292199c57324710c162bf843685c715e42c08728855318e413342a78e4a0d62152d2d303010a86441879083033c4c0318180813f01f40de809e84731c3c9ac423380c6399a0f0c07b03a202420eac1b30185061603f920e83030584734416f850e19a2052c24b0125028e3bd80a4813f039404ec40f01850196734806380ca4b4c04e8063054a019204ec06500c60b8c144833905e22384032806305c60a2419c82f926d6028c3888e9304664b4c1ef406380ca0b8c388870f013a0204031929f030a00ac1fa80c1265d018e04e80810552028c04c809f00ca018c17187110e1e3a9c755816f1d520a1419a833904920cec16f802d060a0fd20b7c2a900c63aac7538225013a3acc05180a10132027c032818100aa1adc357816f1e3e177c99392e915ea4c2496c8751260e0ecc75b416f8146026404f806505c61c3c1468415066a0ce4332833b05be19ac1f5409d80ca0b8c388870f013a01f40c2802925ea027417182a900ca018c0c085411e3e0a8496f92d903c205bc302824f1d0d05be388807d05c6061407392cf030e019498182a901460264746816f006a4db204ec2a90146026404f806500c60b8c02a870f1d4e3aac112809d00fe4af4142824904960cd419c81e50f19027611280631d6a028c04c809f00ca0b8c38782331d520a3419a833906760b7c1f5809d0cd61ebc3328661105a10442de87fb1d6e4ecc75940a380ca028c0ea82390ca20a969db82a483ab075403242398146020417187110e1e08e40c2802b07ea030419e423981460aa4032806300aa1adc3578ea71d663aac1128271054e3c7c2ef84090b8a4ae447c92f68147019405181d587e24b4c11c40a380ca0ccc1718289066a4dac05181d503a24b3a0eac06500c63aa413792a68147019419982e305120cd403080550e22170c03e92cf030a039c0ea80c307ee1bc4052807700f2028a378c06505c60a2419c82df00aa1de4439878b025e0194171828906720bc40318e9a8ca34b4c03245c380ca0ccc171828906720bc40318eac8667019435d86af06660fc494f823926c64ddc1a4830087e303340328063254d0cce032833304da0fc494f932e87e30194171826d066a018c7538271268a3aaa199c3f100ca018c0c083330ca23c7a199c3330a83019494f828d265d0fc61998065067a0a141f8807700f23bba1f8c0630302) (q (ReplayFast.packedGroup 6 0x4d1e32a8694936312c428f83250d8a26c4499c933268b1e9c9a1c8770ded26c6040807f13f20c9436291f910ee1e9c31689b0a673020403e810105ae158436085310a254c06980871a9da33b442b0533580f601fc31f8268a66301ec03f82b1262d4cb603d807d0a5a049c0d353298da61bca993c6e709354c9629484bd1ddd408e129824d20454bde05a80b1010201f497b85530a1d403e807824f21d9330e3628cc2a643162c2d4530ba616234a941c08100fe18b431989aaa0cf10fc23348dd810201f429284490a2122c699080b301624a0c458833911b940a609582e691bb00940588141029a419c46e814320514c864589283004a02c40a0814d137602c405384cf25e61cd40f153178c7a099a98ac8050fb14c1e3c687fd0b4d22c6941894302564c1c45893118da60b1417389350de54c36908872ca5bf0c9496f5307816202cc19c9306935726c44fc89aaa61705c44fe53098d7e0b6a983c143029a40a603d807d20514bee36992faa60b41cc0c49038a6071f543e65265a4ca226a980c7dd17b14bee17391e9126b1d6c440488f82e2223c18e4933810201fc3168633126624d297cc53126414bde040807d25eb113c2885283928604ac94192f4926727e449949c3938612c44f9528383a2249c4af83230da60b1494152f5804a02c40a7814100f601f40a1814d034e1c9497989ba8eb31d6423352f38dc61c22978c2e705860b5a976c82d11354bae3ab878c9dbf3b7c3c552e99e3e1192973c6c51d6d419e37184cf0e6e1c22814d0c52052062483352e5850607b410c52e3809e024a970c62d0c9a1e9c44c92bca5bf18b4118879126760c6a96ec1f303ea1b0a96cc40106c60e9c72883e0a5a715bc2a952cf81ca10d2964c40506c617141d352c781da1e52961c0790806207295fc5ff04854af636a872ca573038495ac1b501854ace07092af836e030a956c62f23e91e0e3c18874a557482437952a986520d02953c05f093949de29584bd088e49da65dc6c523f20ca465d52a586520a6490952a390a2182294fc675253b1d5c43e4c41988213ca940c0e301aa3fba935c03301091fce3f987bca4cf18141ee47718ee20212930c27f056d496613f8336a4a320643d5524f819e0fe43ca48878086221a926c07f050a030a924c527034d14fe1dd846100d214fc084523d81f648023e4c7450ec11e5602b87c882eb03a40c481ab02ea1e5409852398b361ba43615227815e02b4332522384de07a41268236a44306e407a81408583035c04942b9858202b415c4edb9db647e290bc4a322e148568fe872aa41f1384928520d841244528fbca6d065631928fac5890b51455e21e84a308cd45568fe934090271c6421e8812a1af162495f508f8ac2411640c889e9027128c9a084671026226a81fc31726953d2639b87289e8f14a43944f458a5211e27a1c44f0a193d06079817c9e7f19143964f3d8d6a49f279dc4790d7a16ca79cc44908f13cde2698f149e6b0c8c18f4f318c6a1ca2797c4170ccd3cae20680d908690e663998728871f0e3c00e83989e4f1e343ab86769e4b013c1b483909e4717b475d42d985b23c8635f85b89e3f202c3d54f1d8e6a1ca278dc3170e113c6629a8f178a2e158278ac525089211ea787c8771a7d3abe3158eae9e1b204441d85a70d4e1192785c53d09f13bb63148eec9e0f112423f4f058bde16ca781c31305b93bfe09e86eb093d3bee37582fe9def0e1c77ac44708f93bce1c384808c1b1e34402860c9de31af42da4eef888e11ea776c6450c153bae39c87289dd3164c30e4ee7902214dc418855e9dcb0e1c92c4eab8a6a13d2419ceab10653b8e3668ee1901621fc8f44edf9026119a76ec6cd23d23b6e43a91fd0e5d3b5e14283349da320c4419881126aa119c35291e89d9f0a7433b4ecd8b2e16540174ead8a3e3ab2765c4490a152c0e1568b029d3f146474f4ec9a5420d020ebc1d7038e030a763c12705b53b1614c825a9d830f7c3ec4ebd8f3a1c6a75dc5930b693ade65d91e89d63135c3bb4eaf80f201dc7524851a6aa2142756c07500e60cac0c94eaba6aa47a2752c58b0c193a8639e87289d3f10fc27b4e9d850a4c323fdc0590ff64c3c95d9313001a083a74dc079080a207274cc07b01aa030a74bc04f01213a4e74b81ab1d253a5e84781af21ad3a4e0d690a4907b0e84108806a813b06dc071809c826b015c246883d249204d2748c5990c393a3e01c83af074208440344e8d9d16456c1dd91549d170ebc1da91569d1341142e2903e9d0709fc1a48e629d03151c227850a9cff06e407a817c81bb037473cc04b244d39de07981b1032e05f24fcc63713f139d60e1855287e316841f84e7180f6069a737c52d0e5139b60d1809090e701344394e6b90920e421abc3570e5139a6060843486a70d4c3944e6783ce4e2c961820c9ccb0b2416a4e6381ca4e3a730c05f037e030a72fc0330772332272ec68d0e51396e940833e9cb306240424e3186920cba707c5930b65345e140867f0575075602f81d4999f011c0484cc991be01a2348c68f08651a2634886890e5132d615b8caf818210c2654c0e1086210cc344921c990b01340484be18c7a09a257ac1c315e92d5e2cc862296ab0d741cf4af78cae030a442c41711092bd6146923c93f3164c31149f7a58204224d0c6350c4523e69c9842291c3) (ReplayFast.packedGroup 6 0x1582105c3151392136c39b820b0e0e4f048cd49e989c6248a4cec4e313111d06319899c8417082c0ad89c884172724271820b1392128450a8023002e1d049e983950bc617b4267909f083e27a44e7509f93be28241cd906893d3283450f89e90a3a10f4948926322ad1d0610589c90942260c4bd84cf0a3a4a244bf420ba77200d40e889c909c6285406784a100a6008c00b93d50416179c2f18395279a22944c1897b00d222e4472898f130a14743b081030c5e15849cd883112463c3410383770e89082e4e493b9006a4f5402f84cf09c62854067805327ae462484f83b301d22294034897f13121d7c1ce874104164e6c49153d7817602dc2a953d59392133c05d80b700c2154c89053b9939202ec05b805d099e4ee29e9d3d307660ee483a53d380ba3d7c1d58f5ca7a3145c99153bf93d2179c9df53cf86f61d129e6c3b3077245e29d1d3a3278623ca9e5c63f0e514ef602e8fd1076647524e4d3bd13914f0e2f885ed11ca107c47e5273887a11924e4c9c9062e46524e4c8e9279a0c5439b87090dc21ad4979939b24e64f2c9df93c3094627229e6c05f00ba0c5c0b4811924614e6e372830b27354f2e03093bd22414e8e2f185ed27464f0c20f89370412287a747c35d1d1d438e4b2829d13d13e3e030805d1f1e438c1139110a793018402e83b1077a3e3a9d1c5e30be24e8a9e3c05d1faa17147e051e1816e473c2e291b3108e47829ddc0bb016e017c2a993bb0aa14f1602f8447093527264e4820912514f0e497820914114f0605d80b70dc6154a47bc5c5044223da8f1d1e31cc645928a8c7af06f9285618b8a1500ba4ef47d28a15277a017c24e8061232a46448c4909f22420ed4244897f22a21b8437293bf93c624ac10488eea2a346548c4805f213e122424e80b90e121c2c3bb873713d2259473188ef053a45429dec0bb016e017c2a985510dc64eee227849aa773154c7d2519d817602a42184fb180ba3ec250ac4e3099e4ee438180bb016e01842a991212772285405b80bb0aa61c0c8c889a722ff46242e2919c942b4ee438180bb016e138c26d84cf0aa602ec0548023002e464421b85e70bda26244e48a15072a0de48bf53b9862e4edc05b80bb099e154c05c8915066e45ca48ac9150d6a056c93e53b7817202dc030805f05fa1b9448a8334a76b4a1c9d8c33f275f1fac45053ad8a5a0e429d5c5270e514e9e7c282211f294e96030805d1f1a443c11390e0a1d7089411190eaa747248c1048988a74318fc9cfcf2105a94e6e030805f05920c029ccc061272f16442ed539580ba3e7c11190f6a72701747cf82252295269e05d80a9134d00263b287f9076600229c8c6190c3617529c7c27106cd1d463a8820ea71b1af436081f6a7130d741d6839ea70f09e41075385815e02b4334538386d20fb29c0c0e1069a078c2b781688a0b1414900537f83de085a9bec0d50332023a34dc3710d851a5e34b87230d354dee273818702e24b347c0537785be0ce47d6537181a601ba9b6c16b0639009e0308219004e030a9b3c6eb0d854d661bc93518b16169a9a7c309251d4ce60da924ca6170de478652838b224a0a97cc593047a187a96fc6eb09290456166811505b5463628b853509e1460e321858f0c0d43361c1838b005d0976319832903f60a5412e4fa989aa3c5204bc04f012d2d5e040807f16ad285e147867493fb460c7d483af2319279e32685c89287443488d86052249249e37089158e6e1c1a489c37508f9234e36284b50a3e3ada289c9430626144c39e892711a613843848a17122a17fc05a80b301621b844898669067219348bb48d386261cf40ec80b3016201fc4f3930b11a608c496f49e786261cf44e180b5016201f44fe84e702e213843848a170aaa433497c82310a7a279a97cc07f00fa42d24fec3130e7a4be411889fd261737e450bc0b50166020403f86b10dc2285a4fec08100fa27f429185110d6637e297cc0b3016201fc96fc339227d249e49389baa50717942d949cd8a3a1b244e6523b8b6a1afc16a4513924e144c4dd499d83f616b2289c51324e2267278fc4cb25e527ce37087068a27120c18980b5016602c4289854d067245cc29b853d13e5269e33e84368a270c4c040807d11ba144c28886c1121e265c9418325134e147478f4513934e243c18987370906144c38484a125bd3c7e3648f1f24754b7e94183250a2a23744cb86c90f56202c96f91568a2702d4058808100fa1acc2a98512a5bf0c9428a86c925061eac40c9338a4774d3c8ab49dd8d820b5a4e1c4c725e526fe36884a71d6d26c643b86f2924f249c0ef89a688d31a9c16e810108d126ae4058464926718ec3944927924e074445e4927924e24cc28f8557121e0c9436289ab0c661c6c3d387dd10ee26c48fc84ab137e27744e1817117b12776040807d089e4be428949b19162243c49989b10d8a147c19289ab0c661e448fe871b0fba0b14369831d02e2237491d934113b948ee46e8557016a02c4040807f0986154491d872d0c82189250bc6230c4a18d433349b18d8a147c19289ab0c661c6c3ee82c5030e26c446e89cd26160c724e6c2c525bd26c696f89cc93571b14040807f13560b1428f92de9267147c48783250d8a020403f84b1136224cc36991e910ee21d43d391fd0c4e18b43198a170c424d36320872c926712c428f86c51265))))) (q (q (q (ReplayFast.packedGroup 6 0x4194841905ca0cb01840af9119272a23ca100c5dd025a28447b283a9220a2714259906502be0802832c0bb01520ea4832843700ba3f048eb806121ca23ca882c1211ec94196030805d230a44b47df815f20c9420e7e09065a74e415a82ec061225e4f248965057a20e0ef48825055a3a60ef48eb4f658bba018402e8f6520ba3d7c82b93a720a9415e7b2805d1ebe415c832907ea0f721dc408846aa0cb0ef484093d307524e6282bcf65210615cc2ee8f65210a01747af806120ba0ea405d80a9086e1a3c82f90649ecb3d942ee83a920f6467482b505f844a23ca82bc3b320ae018482f93a7844623ca83dc3a91eca0ebc1da83b320f615cc2b79086a1133c542aa507ba11241ec9ccc023002e4a4626a83909ecb01747b385dd00ba3d9494893991eb60ea49d38f61076205947b1539980ba4e629d3c05d00c23d5c02f89a71ed217140b28a090dce177c35e849aa74b008c00b932507214e662b7857327033d8c1d88f60a52301747b2805f1eaa3d6c2ee81651ec60ec42448f610ae6277a2eec3a9017602a402e8557014a177494884311ec14a462ab9290a6fb162c31585a8a6ef16442da52c78d7a1ac424d447388e6224a948c5dd2056029409680b9016e01749488fc9096a12bc25489d313da4f14375937712754a4602e80a521ef057c7d050c7817202a434385fd0c7e0aea2eed0c721ee057c2ee5263817602a48a1c893086d17760529143076a17748f0c6f710fe20642b2420f841e0b7c8f045dda2860ed405283a9025a02ec05480610bba10dc89a9109044623fa2eed143076a1774052812d00c223fc872d0e50446089c89a868f222543968729109044a1a3c8785143a1ee04b48a184b5095e04844e951438bba02941d486fd025a02ec0548061239e44bc21b868f22b6089447f9143239d177605285dd075202ec054843123a517761da83a9218e43dc0af80bb0152029421891de8bb3177435885d8a2871bdc43f88190abe145444950f7814a0ea48ce806120be415c86cc22311d1431e05283a9017602a4863843120d5431e0ad80a5075202ec05490c70862463a863c0a5075202ec05483b508624612854d197076a462a84fd181075e462a820d185075e45ea815c3a923393f1e11291488f4343ac9d24201a33a4612052c3a900c20174011801708420e743d08f9f22320ef49e69187014a41a423a83950b464e5487b80372716079c10040a58f420e7402e8f9f077a461c8c4805f2132108420f83a9025a02dc080803501d23f1c3af87610ece1e1c99592c10f8e45ac820902b014a4e040cc8187218e04240d584590262120c27240a580c24464054801722964e4c13880a50545410602e8f9f006a040405b805f0042021441a818704961de49c09143049e452a7e3c05d1f3e018488c8a15a71643da3d0c7a1133a05941de80bb016e154c9de47a1933a0ee41de839d08420ea4011801702b23f1c3d0839514293f1e05d84c3277a3c549224a1582ca47023d0c3bd0b46120c0b28a1484031d843d082009f63228c40e4a1580c2017c00b90a9225e4204883803501d2079c111938b0ebe1d843c3932b0f4204c40ff81ab2356092c86c834b26fa48c48208187010927a62f086e727312726366872a933b04b44ce84b5136d26761ce805d114b05947e0441d8a0e15421cec41f13660ecc02e839d083a3e9a236c023002e18ec1c9441d876601741d881651fa50e761d983b1017602dc02e839d0aa626721cec41d07620ecc1ce873b0cf60ea44e4846d142a27a44524a1580c201747c981651f1927a6227848309ce01747d8850713d23f5450a8fc69f6302e405b805f093e1bac19b8fb0a12b130c1c84a1586c64b2472883da914b0eac1d9805d114911b61d483b107660eac1ce87250e76272409680bb016e01742368553142a27a44524a15816e02ec2a980b900ba4eec3758a0d866e3eba4f4c4c30d5911b67e88fbb0a1a3d0c23684e4939302ec05b805d0aa226767e881651f490e761d583b300ba0e74452c8a51f390d962968364914f02ec01182c6914b01741d583b3076205947dc47c986c60f6a381c1ab258d1ab6011801707210e76011801707520e441d4839d07621bf435693bd0dfa02ec05b85510a4a1ca237ec0bb016e017438885510ec51ab61d486ad073b008c00b85b107250b1e31a83ee84171e5426188a6825b28544e4820b24c61c0c09682c709b60e72356c4710e510e761d480b90152018402e8023002e0e747cf9119279a0e542f693c3057e4e4a1cec3a9017202a4030805d0046005c1d983ab1f1a3e741ca85ed27860afc9d342c787521c0c02e8023002e136c26789df073a179c2f682c6873b23cc4b580b90152017450682bf053a3e541d9914a858f28241ca839b279a3e7a096c9c9273627a493184e3099e25fc36f84db12f610f436484a113061c0c84f88a5142a018402f805d00a6008c00b88e50dfa179c2f6899d130a0e54104858922323e348499117073a033c09686ad00720b1c3e480688dfb27241059263273627a427188e5099e25fc36f84db12f610f436484a113061c0c4ab909f0dfa285405c80b70152018402f82bf131e0a74887909527460b8435685f7228e161c42385dea51301747d3483d8a3a1582003c013000e20f2931c20b139202ec05c80b7062e4edc19b84cf0aa645ca84fc51d1032) (ReplayFast.packedGroup 6 0x130c7ac90609d1b0fd402e912d08ea3d6c83483b320d52706011801708e20e422eec6c10d6a127a1fac3a9017602a4011801707ea17744e08e8d1eaa0e4429484309eab01747aa8f9f077645e27aac3b5075a3e72746c9c107ea0ea402e906d1f46461c7e383af22f927061fa82010a624a9c74685230a5226647aa853d13813d561008531254e0fd428a8e8d0a523d5418b8999087a119c405887f136e3d5e36891e89eab0c5c89789bd096627b2746d02b0bb90fd61fa85dd8ec6056484343f5875202ec054805f07ea018c74683b51eaa17748574f55875208047dd83f500c63a341da8f550a624a9c7ab8f5922cd3d5e89883f49eab02ec05480610bba44e2746c3f500c60ea405d80a900c23a342ee91329d1b0fd403183a9017602a402f8e8d0bba42aa746cfbb07ea018c1d480bb01523d54746915b0e52457c34584329eab0fd411282011eae14c49538f5502b24202002c0cd044a09c440e87950ebe00140334f5787ea3eec1008531254e018402f8f57230e427488f914f1eb3123411288ee9eaf080429892a700c2017c1da909922324e4c7aac48711dd0fd61d4805d07ea08cc7cf8fa3075a3e9c7ce915b243a0ea493143f582b23eec1008531254e0ea402f805d07ea3d647af8f551ec612341d68f671eba456c83c8f5721c623ba7abc05d00c23d5c7af8023002e19f41c98f690bc23f32845c3a9017602a421b89df0cd612d44f68311277d41e605d80a91d42450a7ddc3a9017602e4054805d054a3eec84390791ebe3d8c1d68f671eba1a3c731915b1d4210da83ccfbb210e0a941d480b923860ebc1da908b20f24674731915b1d41470e84380b920d242141a88e62a10f470c8439081077a41fa843c3b50766421a8e1c05d27023d7a7e6c5c513c53eee15283a9017602a402e81590ec63f347cf8fa3075a1a247ce8fbb086d3f363b182a5075202ec05490a90d1e10dc7e6918707763eec8bc4fcd8ec60ea41d783b522fa3eee8ad921c8ec73eec3b183b51ecb0ecc8c74763a30e15a61de918488e70174239856907623f3239ed1c50776475a2b8c3af076a472a239c3b508e515a602e8fd288e70ecc8ef420187523d9410084730ec61cf41d983af076a15a42b85159817602a434891ca8ad33f1c8e48569238d15c63b1873d1eca0804239857122b20ed41d78063075202ec054872922b617748e55159876a0ecc0ac918e8e7b3d9423987630e7a45641de8159230945660ac91868e7b11cc39e915923ad464613a931a8e7b1d8c1dd82011eca11cc39e85690ae2018c1d49159238a4576394915b817602a42368432a2b31d8c1008f6508e61cf42b49131a262018c4495131875202ec0548432a25f12b425289d2a20b0a3c1128f8ea1ef08b48f8508380c61ca239ec063075202ec05491d507760ef48e191d923a23f1c2ee457181721cf439c908321ee44142b8915d1cc64762882d06522b20ef48ad50f78e721cf405c83b3076a43dc2b8906522c143de8f191dca1071ce41d480bb0152420c1d983b50aea10cc8ee508380c2420c898857120b9420e112873521051d8e2398f650ec605647dd508391fe3f163c18d3e9f7701747cf8fa307623e823b1c2011eca11cc3b1908301520ea405d84331f8a3eec1d480a9017610cc236921a9f8b43dc02e8fbd9f8a0eb47de50f78ad23eec449508381520ea405d84331f7615a402e88931fa5419e00b88531faf18f43944fcb84424e3a7ddc0bb016e017c35c86af0e22126c2aa4763875201747e88fc3075a3eec3b18fc78046005c23b83908ec701747e18fd11fae0ec47e58763075202ec05485dc88e708047b2805d08e63f1c2b6815f1f49419605c80a9057d3f1e7b2820108e63f1c1d4805d20ca0eac0af84d50d5a3e72328d3a90ca14196239805d21ee3d927e3c47320ca3d92464c51920cd11ce1008f65119211ca504c0bb0152280e342843291930ebc1dc8375220a15b4464447384023d941d484730ada057c26a86ad279a45ea239c4731193057c8c4447387520ecc239857709aa018c05d80a90d5a47342eec893086511ce0af919084033d942ee812d1422080484184a108e628241cd86cf13be47a443b881114060ebc25084c3138a11ac29081191191280e8418f6502be17740968a1108e6282484184a10d9e47a443a91fd0402018402e8f8d0b8a1caa239d083094208042ee812d14223d941d480610046005c7e3847308ea13941ca86e70b5e27a62ef86fd8c8247fa239c5dd1eca08048418fc713d21bf41d480bb015201748978f9d07563e8421b85e114060de423989c4a25f3d940af90829f8f27a402e815f1f4d27a609683a9017602a4011801707663f1c0af909f232611d421b84e513d20e527e3c3b3075202ec05480610046005c7e3815f08ea0e542f0843711e6447411190f89f8f0ebc1d983a9017602a47e38437220b057c8204fc780c223cc0af9041222e1a3c7e35083a20a420a883d1e9242a21d2841c2010bba04b450883a9017602a4030805d138a12cc8418f93225a3ee41d583791f923f4c5019107086d44b61d486aca20f269c2f093c71411420e2ee812d1422271425982010752008c00b8391210543969d39108a1070ebc1d983a9017602a403091cb238e44ac21b868f20be3a2a832c05d02be3e7a100c5dd1eca0804882841b025a284402e89c50966)) (q (ReplayFast.packedGroup 6 0x1743a780b901a23e64210ca091ebd07861d4805d014a08047e483ab1f720e7423a8005020202ec05b81af03c24ef2105c05d0212082c05c80b705be28321cec0b700ba04247d7820b017221e408480a5040211cc02e8fc9000a03a41fd820b084202dc05481e3073a11c4029874d035e2674184892e88e3018402e8f93017209c413c8f9926ea3f52210c42113450e7603980751ea606647c1420b80ba0d2c7d74201875202ec0548005014a10c407480b70152017400f80170aae15cc9538fd1035e101c246846d0f1e074c3f888c30a86139c0bf8f83031202447a941e18d5a3c547778554821301740f083a9000a017c7b780e90b021d8c7d080a507f60eac7ce8201035e12341058f95073a1e2496092890466008c00b83910726116423885b106ae3e140208109030e1354918420b80ba017c7b780611f1a008c00b827101a2082c1c8420183c2017405285811f4208043b1439d83c2017405285811f421d8c002805f1ede03a423682019f4a15bc1ce812d1f8a28420f0c0a5075202ec05483b30afa080406680c7014a0ecc02e8233075207848a68897204107861d480bb01521a4405283b300ba08cc1d48763208227040f086871cb9078605283b30402031c81780b90152005c0f082be840302941d9806104021d0c88e938b21f11d0e10080a5075e01843a19117271643d23a1c005006a080403383a90e861e8405d80a90d211d0e1d480bb0152008c00b90a9252210c2100c0a507660ea405d80a9040215f68548d39232508063b082010b02001405283b300be426c07483a9258200d405b8023003e005c1c888a508b240bc084857d030e05f48654581875202ec0548d3900ba0014080857780be05a2236c1af091a04c2100c0a507660ebc1da917d22f615fc05283af00c2445c1d9917b0ece1f1c3af87ff25b60ea405d80b9015201740108437134e19ac34789fd229210242e28273044a0a8c98d865304964afc8a040a5875202ec05482010aee3d3405293cd08d902962bb80a5231511b669c9184814b3d342bb820100c244641d48fcd230a033c052875f142902962bb820100be42641d48f4d1f9a461406780a50ade46240d783fd22d616042bc805d0e86224c8a5834d08da1ca2449c0612232014c11282711f61029610085770752001402f90991e9a3f348c280cf00c2446402980a5231206bc1fe896b2296224c138833d1f621d7a4b5c577000a017c84c80e907523d347e69185014a46240d7916b00c2446402e8743017202a41a6846d12d604c4097848305be3d3c23887290d1a0afa7a7c023002e0e549d184e492d708042bb83a91e9a3f348c280cf00c244649238765142902962bb83a91e9a3f348c284a10a6204b40528a111e9e452c8b5834d12d60d1495086f69e9f08042bb83a91e9a3f348c28531014a018482f91189e9b001402f857700ba04040b445778aee0802452c0a90046005c0488391030e2292736c023002e280e2a78f15072115de501857711d1225e05d80a9002e39b444b4ca985320ca41a3446d817202a4011801708da0af431f8392940701743a183a90176280c0b28ca920a9280e1a880b91cc6059482e90d920ad229622c8108912701849c991189117154c2854577a20a3e3c11190ee840301740028f9f04020174452805d0752008c00b857708b211841c88fb48aef017408080b7003e0fd42bb8f4f11163dfc0cc817e9117017408083f50aee3d3c05480170122017402f8f7301d206ac09887892582061c08480411f1115de02e805f1ee603a42bb8f7f0356222c2be4577816e007c90043f58942017c78a89bd093a14c42a2812d138a12d44e94201800a017402f8f730752120c1008fbf07ea3f0424383b71f8615dc7da457d807606240844577820202ec05b90890d5911d601180170a520e421fac05d02ca3e7a100c20100ba017c7b985730afe3f0c2438fc0840301747cf805f1ee6229424381a5895212b40968a10800b0fd40b280bb0afa02a41d48577086e001423a820100c2017c02e8053002e08cc7ad8f9f1f1a3dbc7ce84071f4e06bc246835d134e1a3c4fe8f950b8a0e9c9b98a031e9a06944494577800a11d402e85771f3e3e741d58fa08aef11d40028f5d0aed15f61fa81650af928263439224940701cc13880c91d4515f6002847507ea01747cf8f9d075615fc7d0457780ba4f4c7b0400587ea280c0028a090afa15dc8414a098176001405483a9086100167e383b9000a0fd48c2815f20fd280e7e383b9000a0ea45018f5d20fe28248424a039f8e0ee423a83a9017602a48208a03213d021e12a80869f9b15fc8ce4fc7800a11d41fa917902be41d27ddc5910b6500161d4820107ea11d41d783b31f7600140af8fc6800b017c828848d00093f1e7e38fbb07660ebc23a8201075202ec054806100be410484b911708663d6434791489f8f3eec1d983af08ea0fd410083a9017602a4241800502be13242189040800b101c03180bb0152018402f805320ee414482d919d08661a2c0d785770d1e419c8318fe900e600127ddc3af08ea0fd484f815f20f93da63ab87eb0cea1c5c19f4f63a18e3d7e1a98e5d20c911d623a816507e93d760af83f49eab08c48f84e8d8c8e4af223ac3a90046005c1c88e8d00ba0ea41fa8201017602a4030805f08ea3d6c834904f20b241bc2bf84370d1e) (q (ReplayFast.packedGroup 6 0x14f49915021a08a157a807c0bf066d20ce41985609fab14dc7064fcf800626424abc00312ad3a9e3688ea69f9b09ec12447b9805200ac12480c10f71282605e80bf14113f2e1428fc783760cd27e1c62f2689014e02987e29f7700a49004fb18d7a17527cec75523d13a963158ea49f331b643964f97838a030a7c9c16b034d3e4637384949363163c367886d13613e3e9378e9e83eb07d42da4a09849200b43dc48518d9e21445044f8b9efa04be097889a9b0312c42598d809f131af435884949f07191c8ff4f8181c610da7bbc5e30b223dda7bfc5e31f753df636a86470e553dee9568675044217227bcc0e5057d3dde37085d49eeb12ac25a8d549ee7119424883ab0abd3dc622986c29edb14d47e24f6b9c8e14d471c4f63a3fa4a1a7b0c62b1a51008601080b9049110e62b384390ded183e2c7864d0c1d20f629b84a32682411441e4f5f86f249527aec5eb0bad3d6e32291fe9eb312bc2518d689ea73b248fc4555856215527a8c7a71e1d3d3e25784b115453d3625784b11b153c8e3668cc29e170a747934ee984f60afa45cc00311713b6e001897a8c1b1b1c3064de38952378a75fc1ed0506092275bc4af0962128c6b641098daa08240844eb58362078a759c6450f2d3aae9ab872c8c1b18ac2c5860c9d530a1c3324ea789563ada39ec6d91db5002606780088927408c8074135835e04d20c8c6d10925021e1938190807b00f404345718ae21cf2745c62b26b139b606580849ccf09fc95c4e5f836e4b4a69cc4431e15333e28b8eaa90d71ce44354a158196397a2a0c3f90a8110760de841c840306f41004395a64a0e52506c63925f128263149182908f070c42349fd8a3a455a4fbc63b1e4520d6063883493bf1cd491748f780ea01e475a8eb300ee3aa49b58ea7273a3afc35b86af11ed271638892cd037606024e1c0b900be01849978180938318dc7744505837a1412052c5cd0149269e39a89c2933b04649a74965808e4dc23bac2830ee9098630a826112ca024c00d801d048603041f7496b8b8a001a4b2c0ad015e090c497c02d07dd23de2e285df135923ce903825a91df12fc23c48a58f7e096a44bc4cd0939224e0fd863323e921e613e821c90a321448f447a18b2618dc2da46778cee4a7437b47638d820c021d1c35d07451d4606c80948e87105414386190cc5001e00387508d5b47dc191832715011aa619183271505197e28c865e8d231a44354862f1b991aa66ea86918c5218ac6e74661978618c47034493894e10f4249465f8a422aa22d8d30521a9160e294847a8a0b03f428240d381a6333a2c0c4490a19064628d81908afb167401745658d9a441a2aac73b0d3115061af83da891f03f42849200883b104c20e44758e6611ce18b870688e30adc31e82be884314ac1fac7391fad06fe0df8336834b197c06086608213191c396889b0f9e20ac17286a90b91029635886b70d7a07bc13e821880c7018c4e284ab1379018e25884a713bd00162e29386800702ec054805f0752001405281090006018c0d283b5076642b42188063000602940028109075206941da805f076642b41d790a722b601742a0921c834b017c02e854102020ea40308f791eda0ec41d68f771ee23df4736915b1eea069423a8421254e3dec24283f51e3a27b21fac05f00ba3de405b801f09660fd44ec84ef03a605fc7b5442180be01742a0921a834b11c4845848503490fae09887892582042a1cec519087e11921a8c1e71f950cf69288566841f139c2a642018a0e05fa0bac49f09c9000e001806382ca0422029c81108c9000e0028109014a0ea40308003076a0ebc1d9805302ea11cc89a91c708ea077c0319161019a0cf411282710ebe4b6c8848e6703ce083a031c063017210820bac17500a615cc9538003014a0ebc1da83a900c244ac8e491591eb23a2a0bac0530af6160c1d4800300c64572029c0a5021205d41008531091a4a9c0294201814a05d41d48003076a0ebc00283b3006a018c0748109016e02a4030812d205611cc89a91c706a2078c10081871ec60fac8b0435180c244d41a89161044a23fa100c0b70152008c00b93ad03c505d61d480bb015210c400180a507660ed402f8175093a14c48f08200872b017c24e80bb016e0e72100c06121ca44d20bac0a500060ecc1da8061226a05d4246848f23d221fc40c9109044615944794175800a000c05283b3006a0ed407489df0dee21fc40c85650ace11b428e851f13ee1e22001c0a5000a040402e800307620eb424482011f6e05d423889df096a0e52238c3a9017602dc02f8023002e12741c8839d9e2a15421cac053021105d60528003075a0ec402e82011f6e01847c88473000a12240848101075202e40ba839d072a077c1888965277e23bc335829d244a3e5a1cac06100ba3e4405d80b90046005c99283951f1617b42f192250cce3e5c47b8fce873b04049d289ec82eb029400183b104020014244810100be12cc1fa8175093a082e2988fc482eb02dc054805d003e005c4ec81d3118605fc9bd8f8102ea02447a84201800602942448109205615cc0ef81d3254e2594461832b062e27b40f0c3410fca04be9aa8d3e80a70c5c4f640038212029400283a900ba08042398fc907560fec7dc8471073a11d4105855503c203a402e8053025e1d343c4807300064b044528f528aab) (ReplayFast.packedGroup 6 0x38d40b782650cfe1a042da86b70b2a4eb69d6872882df18ec143816f049202fc01681f51dae06041c8867b1cdd044e29691f3005e044c23d4e358c72164c71a85b49dd714ac77553ef834e071490053ed8a6204ba9e1c13d093938d631c93c30cfe4fb413547318e624af471a85351c894a5e3759296a7db1c3c31c93c30cf64f929f5c11905b93aae1918eab063d315662a8c369d6f3adc6768d0d095e34ba75bceb7096612c467153e79f321cb462dc6d518b54f0e9e1823d0b2618e42da93e70bc6199c05782bf04d6067c18b82dc9f2b443c8758f948ddb1bb436153e7a7864f9c11e863904d64fa607082bea7cf18e438781d30e7e4f960d18728a7c71f3c44d53e18a563c729dbc6cd276d4f7e2f186e10bb54f76296816508f5073e0e7806ea7b706dc2a953d9839e3e5a9ebc5270a154f0e2c98639278616d29eac3990a4e0fb29e9c2c50412495a9e6c29d27694f0e31c82650cfe4f0a9e4c0f709350bf602f80b7066a0bf29e3c29d11c94f1622b850ca78709a4132808b079f0a0415f412f825e272200bc017004601741cb83cea78311541f74f518d8e442422e8f50a77f33742568d009217000c48553bd8766001a9dcc43f087a343a42ec11910b913ce2798790a76f1b5c36c8c42a7634ebc396529b8dc21cd426e929a98831b5c29e844318821caa908d2111d194ea61bc8d52a74f14b423d53a5865244ca9d1c4ab1bbd3a9e3628ea68b371b9c361857d8b3615f29ced17d005d4396369858b0c5643925dec4ab09622ef29cac37509014a76194929c9ee718ac7b950cb897e3bba41cd0cb10714c863df87e2a4131d6437b4f73a3d24824990484390224e5423347b586f23522114c8430f6a08a23e1c6451ee5028e05187c30a854e6636b84430a7a310439750a98e661b9418590a8a72b040416d486f865221bc95447778dc6132c3bb5393853a19d29c7c4cb0e15472e29a91caa6eb19345c85241a4824d42479c29911e542269ba833e9243163c36e86430b9308242e442eb80b20bac4904dcda1123732029c43d00a54e2e08084a108cd4e1e145937ea70302bc2a9537b82320b6a9bac7570fcd4dc605f84308cef0a7433b454d882e15329b7c0bf08694dae14e8b82a6b30a6414b8b14a6870c4c9a552d38be24b4a997c2970ce9114622886c2a63719148e15305a5821fd297cc30b251d13ce40f84f2a5d3048c16d4ee7895e3b9c92a52d389c60c6491a52bf8a6e3df295cc29d15e14ab602781a6a55743342d952a38c8a3e62950d28718314a7614a93b49d0b1e9c742529188260fba770c6d11dc24952945c87d10021722782c63b1e094a2643a86f2a4c7417c1458216a4b718ec83352338c7616ea871d0e3246549466d0862d1755217642e81a6a49f006c0168390a467366c28b8d98a45f37143168bb0a44b4a8c37946618cc218a43168bc4a437105c2ef4c5598aa12bc60b52158286125a7bac51d0a3238a275bcd05096a337270dcc2f096630326f3c4130aa5377621e90aa9acb359475b8f751bcd35966ee8d651c35481e28b8df09bbb37746fd84ad1ab1359625384b31ac9386e6c184a51c35379e6f384a91ac547de20991d6a3eb073c97181a6a3c7163c32186089ce301f473851e1891a03a403c924e97f347a436986d117f1477e28b8c1c848709ec12151d98da21b4c61d51d786d20fba6eacdd50c5a18a45dc51d3a3a638dc3168bd4a3a718a43188bd2a3a3375c3168bbaa39b14b408d84d90901472e29b8d0ea39318ec1cc51c5a7621cb28e1d29f1a7d159629b84ab0ac9467627192329bab46746ea51a38a3e2ac28cec631176d4626026808ea30b145c6dd51838c821a527eac5351fa945f6374859d0d8545ee29e85351c3545e667a851719e545865428517150d457e29e8e12a2bb48248f4515b8c7616442f085b2a2b31b9c36151578f364a2a8a6cab50a3e37228a5c4d908f545267a991438ab245061a093af250d44e66e0851f155944d667a851f14fd44ce14a9212a26318ac6ce45558c7a15526f4cde90a2e146c55d4de99bd2147c55c512f8eaa1bca896c641051e1a62895d25b0ded3ec67d88494a21318ac9559350935718cc3d3484186f23a2c4d58840a1eb148487a51078a3236da882c3791a9d43e6257837908c943d628c851d15a143be32686d50e5543960fd920aa1c7146428e8db48e1b1ccc2f9870ca1b312c462750d58be6138c38650cb887a1d4a863c5370e551a5e15b8696a15f1624367920aa13f190484f50ada6de1a727b9d3b11f31203640c880d10161b5c21e85371ee542ae36492e8a153179c38350a78d9e1bca84fc28f0d2d42763208f988d370dbc34d509b894e12c470950898c564222843c0c1015e421a303c58f0c9a181a84bc0e5056d422e21586929b9b37343198bb6a11318b45d95087856e4182842c5b90b6a17bc1c850838006248a840d081154a147c6cd50818a3a1484555507f851e099283ec62b19ed41e6110833ea0ef18ac6e050758c563742837c0d9012141b63158aaca0d73c349a1506982d63d0a833c59120c717842da5061881a105434c4e41881a0fba70ece410946387282fc6e70ba941768d991ab0756468a82dc4a71591415e0018982a0ab49042d45051851a1a62827c6e10bbd410637385dea05f05c454e502b810247cc23c847b06d2044c01750238dae)))) (q (q (ReplayFast.packedGroup 6 0x5bc31d8731282621bc5eb81810e521a3462682b71de232d4015920104164f5a15bc119034d029e05380b3056d32d62da85bb0d7e4ba41c84bd78c762f5c1f78c018b2a16d25ebc63b0d1a1ca43889332941b05ec9e2486f8182503a398c1a10d2d1a8613d82810c3d1a5e2c9870f0c7628321b5c27b04810686296852b0342074475b8d650a4e145439087250d2e2f5c1b5938517524744194834110de1cc43f186c90d42334c3ea8e0904620c6a5ebceb70c76503496583030d3219043cb873117511a5e75b8d65094218ec1478cb5189a49a406090ad0aa217849e19411226e4e145d491d11ed621bc398864d0d9238120d0c1a103a214ac29387250d2e2f5c8e88cff165e2eec14a94171e12059477c4bd78c7650349658cff17760c0c34c86410e631cc49d792a88d2f06840e8852b0a5a149c1479411133a2f5c60041a18c761c9429581a10d2e1454a0141a18a561a5c0d081d10a4e1454392863b196a49a48568fc50dee22043f585e105b60b7436086b502ca053471c849b1d86472a34bc52d0a4e1c940e894110b2618ec8ee94010b71073e02581ce86d718ec2f085910dce3bc434b86c3015a0daaa0bc515274a33faa0ac6c91b494e1669f88810fd63b0e7cb87969cfb0ca419f92130fc61b243508ec31cfa1f54653825306354dc60559370a68f4e1434b52cb8c7617849a34c4d817a4b2a5ebcdc917ae14d462654139122498265ac0e5196950462c9863b0b7216d433f89c10c3e0da413d83ed281f02bc15b4e6d807e39b2a06c63b0cae41844e0540b815a03042188698a81306ec900540786d200baa01c6f710fe2064a0194058c821e5aa01c6990836159c71cd22f1c723242a00c36920c20fb29a2c31327d545168a28c7f096632828a2c4b1228938e63629345064a2ec2626ccbf1c7237c44e68c4ca7ff0fcc2ca93fd86d216e28eec9c10c76164c8ee93fb803600b484253f981d204c29fbc2b104d54ade146833882df07440b746518e1e4adc32853bd8c0a08da9d6c36f07d9386e35e85b8981b386c25a8c0ca29f3e8c8a78225223d4dd6320861e89db1f5443684ed06393bee5e9864d17a104f609e92971df60a2410c4de79bce1442334c28d0cd14d9e2468702a4cb128424e8d6482df05bc31d85b923cb1afc9bd4f97a3364aa47cb519b86460d027cac32317b131be164936697ff149c69f8fc510ee14c43ea850d02d61e5c7ca8bff18de0c945ec50eb8a4e115c0bd90eb25221442875c52727ae14341f7817b2485415e0bc850c9c23000c72e88e4981b301c60684b1182d1a5e34e8e110d2905be31d906702dd0dae35a82c926fe176a0f9c6e905a21b0a0b7c16f049601ec027905703e618ec2da91db0b2602a405c80bb0cd21a5a160c6c925c107ce0b7824b009e0b040b7824b20ae18ec0f9852b0e721a0434c41f382de092c0f9804f00f6466a0f9c1f302de43ac1b584a11aca04644ce82db0d820b0c35a849b092a04ac2988c550db24994943436b82de07cc9f5899d066205941b550eba1d647862508d6502320b6c7e286c10d6a14c424a50eb82324fac4ce82db06623f1436086b50a620dac0aac4e502aa127a0f9cf2503e53e1631d824723ba270272ece5d1f0a43ac8705145896a31e21b5d153220209348a2416f809e05bc160836a9ee31bac7b8436b86d618ec0b7804f00f6242c8ed51dd8c46196412051db8b6a1afc2ca859705b64756088802ea3632e842588b9a86d705bc027807b06d63c948cdd2e301523f42749c8770faa3cd45b8436b9d2605bc027807b0c76242c7e8836a90bb0b2c166802e86d7415c02792e301564e1434c872523360e44929836b27ae480442e519b8a623f145dd51658d8a4d12168c2cf05a10bf603080b905f91a0633d86810e51415e027885297532ea45ed84af178d3e5e5bd864d16f93e569ba8b9283e73a4c0b7824703e64dea4d8c6c513613a4e2d7816f0c761c3c4e086230cf619647494bd797b614d45eb4e93848200b402793ac9cbb4fdc7ca4e11882210c2168c2d1005d1f4620784308d031f440c0416f809e01ec340816f1e4a0da48eb80bb1d25283672e85b4883314dc70842a58a624f5a0b7c04f02de022c03d863b141a099415691650a5a0e1408d927b054a1ca4344868d0b6a1af42cb847b1dd6466c298841927ae3e5c00189810a6a415a8cdd19b1f8a3f3a8cdc02f2336152c0bd8510a33705948cd51658c762834132804f072216542da868d054a4f92600cc01226f3f146148c9b06464ed2506c681009e01ec0108a0d018209240168e930721442e191872f26ae0c7a506c6810042013c03d8a0d1fa30e14749c11b19af045416d82cb005d2836972825f0d02013c0b7808b12ca18ec1c89253005a0dac12480bd04da0a140c08eeb08621a643928a0d03321442600cfc519fd2ffe600864d17fd31be638864d18dd316e9438c5b0e5d334e66b864d19a52836900855102320b740b2814d093a3a4c6b28a0d236246ac8d990a320e647847d74a0da3ca442c8b291db23aa44dc7e891dd080a171411080cd27791a06027816f0c761c3c2c989c10c3e28347758f2506d208fc340811524854fde11382211f194fce1918f528d033c94045807b27064fcc34053f5824e0b729f9cf2524f6000c7e7897f13064fc629b8fc48d03112429680c302f206dc286416f8c76) (ReplayFast.packedGroup 6 0x12c47264013801e004c1b34f698c8e3a3414e889d1ed2228276cc2811db2487a2dbc3710a2214348fb85b6a4cb18dc93242e980ae0164174540d8e460992a03c63d04c93c5e145821c8a6714cc78b540387f21092263c735098d4e3e371938ea8032174017810d05ad482621e84a724114ffe09084d908f90dc635e850d0a220dc494852eda5da1cba9fec7110a4e0e629fdc41307d94f9e1958340a7bf049c78a48298a8605dc3c98828a7af16642eb53c5a3e611e2830d0610cae18729e1c80111394efe1f4850a860f0c1c94753858a364dd619387a6a6db0c1c732413d861204f2874c4a721d21bda97ec1b100fa038c97e52d1836a4b429b2c1ef04354d762039388a6a30fec2449388a5eb01fc14180c2a5e310041b1839e99930eec66452cb81ea080229fc0350a7d22260d78888a5670d741d6846106f93aa630c8ea8a55303642068091003a0fb2932c5930c3d16062928580a4734ebc8cd51fb858a4db28f2d1770b8a45aa8f0c3d90c394776001897ea39705c49b2514b8a5a046c8a540ef81de03a4233517b89b23c52248c43d092127664d185370a6a27628a9c53712fd20ce28e84b110653f4e26c8fd28603018402f86bf0d620c0289ec2c30ea544de21e87598eb247a287ac2c505c943c631e873b05621a52874c87721cf204493950858b2201849ef50678daa40963238e8d1ef7162431788991136227441d882b0eae3dea80fc2970c62470a808c6cf0de621d48fe8e8c9fa70e1c79c4fd1853a4d7a508c48300c6274c2518a109f774b74124400987f60022263c6e3098d2f7e31a8bde9bd343d46f44f978c564d4201ec0c90079073e29181ce941b149c5064e358c7e38d279cc5251e713dc637291fa8e9b015c3a6487b84ea21ea01cc3b9007201a2381c0750e0526ae36389aa9ed7157c822872e9e131b1c3d344c7898e1c1277dc29d24253bc60908eba9dcf01441c84ec982820b3416b4ec381c64cfa75dc4d50b053a4e76486f29cfb0a049594c5b9bae18a46ec42ab84d609a4155824898ab14d49434665817a02fc3324c0d8c3e1dd42ef4be38ae23f4a378c51d1dcd0b461688f7083eb149c0fa46978dd6126a2b0c63b1d750ab60e1833483eb4f5c2888e81037a030a0d0cd430a3a35220b7cc0d18a900860b7863b034209ac1349335055a158434b81f5004232d22b0c52d0a5618ec0d0816f04d62f8c33f82ad0b5e1bc442289c10a4e4e0c209849305ba074405f814d24ca316c0b282691dae0da428a828f0ac210648dc45618dee21dc43f8881102220643f583450ac138e60da8ed69c6b165c2da4e298362480220cd17b083238a262dc165029a12720fac63b04d20ab462d85b503ea164c4224c5b8c7609a403f826b0b5e1a34378935d0e51260e2cb86f0855b18ec134826b0b720ab42cb8593049111463758450908b09a413582ad049115861ba863b0722006c134826b055a092471a89c107da104c0b2814d093a158468293b908c915868e585608e9f14dc42241a18c76419c0d041a7859248e20d0c1a70942068431d874f024e3bbc23d86b91dd638e47e78003130612ac4bf4bd19db6000c25889828e9f069c0e8874f03a63adc5d48119133a315436c92a90fca1f843e791fd18b614c4932812b029a4bc23a7c1d323c2069a35bc6590d421a62340c23104b1082e9df84a70966337a0e7c5451e85069e10585e122b618ec0d3873903a23bac0e781810e9e504c2bf869c8417069c0d081d10c763bac35b85b90b6a1ce43408bd11dd6082c34c4957849a0cfa0d3c1a703a2255c71cc63b0342049c7388cb51c3611fa65ac38d1fa130061c2844b08fd255e4ab890b1f9e000c1948f53133a248a5ffc62d192d2f7e32a861e97a31a34a0981810e510ade3168cfa834f18ec83382b70c7616ec0b781d1034e2f445ef82b7034218ec2dc86b70d7e165c3948e39048e1a3412942b78c760adc5f1cc0119690ade31d816f03a206840d38bd117be494c2d786f1048e33fc15b87110e521a34129816527d50ade3bc91d1165e0a5473e8c4d24020ada5efcb81178e2f6c5cb8be317be1b2428e83230daa1934396889923a21e9a5e8c1a70c76164c5ff8bd10b712ffe2c9863b0bc2195430f87750bb12f460d081d102de18ec5e88bff07220da48ee4bff8d2e014497482dd059205941988e9297a3164c5cb8af9133a2f7c5c08b6d27a61f343ad87d5114247c49f3822d26e91de66d2851d1b911bc631d93fa8b873eec12044938c7616e40288bd0834f069c31d91e50b69082e90c85c2834f1de42f081a7041607440b7863b26f61b0435f82cb059216e412383311f8a0dd429893d70de2124c89d901b04aa439a3bcc1a703a2479431d93ff0dee22043f585e117a24ba436082c917fe3e5c8ff46518102501a0d3c5930c7616d42c9863b03421c3c394867b0c3e27040e886f7041605bc116863b0b722f4400d805125d21de416e81a70d821ad40b5841d02ca12543288e93a202454c12a90388ca321fc74986509c7305949a54bd18c764ff4842425397a244f4812825321e12f465e8824d04aa407a5e8d011049e43a2378c6f710ea47f443b88111f8a1bc45e88efb25791bc61ce8535178119465c38b83171a2e2471c880c8b871bc40c086510b8538e65c3851d1719334e97a850f17af103c2a947318a3a33ba105c1a103a2)) (q (ReplayFast.packedGroup 6 0xb7c1a882f28b9b0d447f5801f004a528c2e683f707f64a0406145cd9fc6529407a8ff7000a3f640d580751fd64b44073933d090612342448ff31fe2105c72f435181f203d617a8fdf000a3f640d580751fd6102407a93bd1fd6102417a8fdf000a3f640d5807506a203d607a8fe286a33f947f38e311fd6102417a8fdf0b8a00147ec81ab00ea4b4407382df0e9a04d67f580051fb2039c00f802529460314a4a80c31fde103c2068ff3026a3fb217ac0291fce0a24a4d821685e7528c19c400585e6001407ccff701ef0a347f3400585e600149de8fe2800b00147ef802901ee03e47398ff51fca0bd410d85d30b990016a4c800481eb52942e283511fb9001600284091fd5001602c94a529660bcc07a8fdb00ea4b449a992bb1fce0a147f081eb000a3faaa59c2f3018202b407a8fdb25a2007c0128099035a3fcc7f38af5283e399c1448ff71e963f8c7ef82251fd625ac42d83a90ada1f447f754b18a7225ac7a542f39fce528c19c82f31fc93a0e7f28e831fe952be00f802529460314a4a80c308223fbaa56ce910c720902968d2d104da00a410b82f125a33f7c1388fe31fce09b49684e31a94638c29dec27f1fcd4cfe140933e84ef09dc9de5495819e52525aac3ab16a91d76191875ca9571d7c03654a99fda529e30c8248a94b0334a4a5419819a5062a51c1b51fcd0bc67f282f11fcd52861d18fe8860b0f2418252dba8323f72961c2df042d084e24481651fe100361fc835f07b9002e005800d0425211e14494971fbd0d261a48846a38f120c24691c6a44306bc7ec814b041b08347a54f0185be38c47f2456d87660ed47f7856d1fe1109e7f282f51fb10d6e13880d1082e10547f98fed00f20fec02d85391e024c3c98981af06b5083629c805b1fc60344113803700d61d7c96b92db084e3f7c13881e710b608347fb82df082e10547f98fed25864bc40d781ad09063f649108fda884f14e47f180d1044e00dc03587690fde1d9c3e3875f25ae109c2de824d1fee105c20a8ff31fda4bc424684851fb2053c7f8424d9fc6089c06882730cde4b94151824d1fc1109e1fb80d127663fb420a8ff70cde0be617c8426a93f0d247f251c782823f62780d2f106b612248e34837819e01aa29cc3b30762471c7a543a585123f9a17cc3b3081220dc9d983a51e023fb429c82f91fe51fce13b82370fe6194aa4ec6c105b5526e1788fe4a93308847ee549790b652567a5941f82c23f928e3cff102ce3f9242dc0d104f208941d0c3b312d50d6e0a58fd885f30fec17c885b261e0e841ae91c71fd10be6209808100c206a4139866f01a20fec32985ff06b60e849878809084e155c20e8fdb03563f9c7ec828905f2030c0ed81be86b70d6c94851c7a83e141c7ed81ab1fb205347f24f01801e09cc33780d107f6016c7804fc98b8a0d7420483a69f733f247dc83b3238d3f261d583af1f91415e2939056a9274b94134433d86560cf2a48c6e127af19549eb548f80220e7a87ed0fd2246088c7d3548d90f20a0c5ef504f8b32413aa45c6d52761522631a86a10cb21a52a43c32b064629a2523c3290656291aa42c04b00dd520e2da838ea90313eca0f547f8a42367a8acc44722b122f628a88bd023239c24d0c08100fe2682924c07b00fa4922a3ec43d094e119a936d1f924da47c24cbc7391e8d22f645e8521132d51ee29484d11de52f8603d807f17c14e3e18b938ea8f31c44a3bc5230e5151d631c8b56a8e749bc27b45d58d6a1afc2ea4a1d8c5e18a450e89f914494a9631892a4a62f01ec03f931692a708c44a940b1816602c419a433d8a3e0cf280fc645203d51c631e8398a4eb51c439f85530dca49d2a38c6e30e7d51be682851f150145768ae8f96993f327c28d851914d9327e5388521193d45868b0851f0a3634728c2d1851b8927e603f808113f151b6134946b81ae0242a34c62925cd4ec69d8919aa8cf0cb428f87a6a8cb16143938692a8c718bc9735461a662144aa2fc1df09c948de2839236826703a4099484b8eb6212aa2ed2d71035111610892f0802b111400a545b8aae10d2a2cc589260d515e070826a8073033c01c52418c564902a2ac6d31d25018e03189eca8a739f43495451885a1a72959c0432565513e36c832726194c7e79f931f26f9513631c944b8b32187a2e4c6dd0b9148962c786432449512619191f1067e41fe116907ea88f022c13554458646484aa21c28926fd1a0627d872885ef0c9434041ef8d86177c0f782f6911b006c44642f785120bdc10b544185960b52a1fc2b9287b18fc9bb543b8c7e16d2168c2d1005d39f620b8e7c926b1b4ca1c89351a7d50e610490f4a86f14d44e453c58a5a4f12a1ace8b09664572a19c05108f150c6162831a97bf16645ef542f8a5a11fa477c44711dd50b632a8e909d8701fc1438ec2a17f01dc03a90be92d710244b5542b850e09223aec75d23e150a636485210f4d2636302898ca83300dca0c40838066020aa13c0ed026150960768176a8474b7412054218c723a82a0fc41327055076273817e86db0db41c9541b8dde17f22e6c5cd0d8550661138066896f122425b541786c610041d05413806601a2a08c6310c5e2e8a219c0ab017e10ca8ebc40d23ad1f1600c87c4a81f01dc03a8ffe8f8b00ac1c947738f8a1dca8fbca9b0a6a2a62141c1ed0506085a1b3ce3d1bfa) (q (ReplayFast.packedGroup 6 0x29609482da813f3dd49038dfa813b0a3495a406b90a600747204027809e1942007c1a50cce105431140059fce00141a58fe4800b3f9c00280ad29460cd2005c56f01f9001e25584b11a0100167f5806b283e3d2c005800f1fbe089413880051fde009ca528007076a03dc7f8406d881e397a013c5c5004d01ae2038ff3000a3fbc207941f1e9601ac1d4856d086101ae0028fef0016003c7ef8271283e3d2c11294a512d6009e0368ff6800b002c0078fdf04e2507c7a58225294a528c42d820d07660fec7fb80070b7a3fd40358fe100fe0a1c061805f1fb200144518026800b00147f3406b801e3f7ca0f8f4b0016089413883fb294a0ecc0038ff50b7a216c7fb820d03d63f9c146806b000a3f64730807d01023f6c7f683630cd208442ff87bb100608ec0b983e0800b0014a518e73035606bc7ed8ff3110a19ec33c8729033613f40bf406b801e3f7c03b83fb283e3d2c1d9800b04e20894a52802780aa4bba007c3a500c2002ca0f8f4b2946003c7f792ff1fda3fac052800f1fde0184005941f1e96528c1ec80271fe6103c97a80c31fc201b47fb8605013a027c1d4806b1fb9027e207941f1e9610dc2b688e6813b01b47fa86850c4223ea013c00f1fde002ca0f8f4b004e0ed40368ff11fee0a2413994a5283e3d2c02a8e9b0ebe4b6a013c00f1fde002ca52806d1fee507c7a58fe7013a52aa007cff50016507c7a58feb001e16f42e88ff7004e027c052c2271fb9027ea0f8f4b051600dc7ee40278cde0feca0f8f4b076652943af876925ae1fbc17c400f9fd6002c147941f1e96528c7ee8037044e0a2c3b387c7049a08640f6802680173f8c007800b1fd6087ca0f8f4b1fde52541d983fb013e3fb49d9930f101202947f0826f0d060bba052c26f045a027c7f68feb283e3d2c7f783b300163fd4a5182771fbe029413e802701f23ccc31282bf0bd226347fb4277843e507c7a593b30fea4c747fa81eb05023fdc7f3827704fe4de204fc09f04de4ef415f42efa9464194668409f8016528c0408f331fbe3fac7fa867f1fee027c7f7400b9fd63fd473980c105de1c9c178826f0502398c7fb8fef013e3f7c052949305e6174ca4e800b0d85027ea0f8f4b04f2027ca0f8f4b292a0e82179c28304d10bc6137886e85df0304177826f08e10bbe0608ff51ce61ca434682bf06a63f92145c3b3106d087e10f8fdf1fea09bc1408ff70b8a3faa144c1af029e3f62140c67f079d07fe11181e7006e20dc0ff87a50ecd09bea4f8fe6843f16f410f420d9fd63f7c7ee820d292e3fda106c28f06b608320f6c28f1fee10547f684171fe614e41b1807900b652541fb8005294607b47ee8fe104de4884989930f073e471c2468426843f0bc443c4211844a529442c41358b2616e2035c03704e652944b5806b1fbe1d7c03087b7294609cc911896b1fc24bd47ef406d801e3f8c7fa8fe50822528ca0f80e31e9601b41128fdf01f30a2c2e8802680db084c7f880e3294a19f4208813500da3f843af87b704223f7c14580f88427038c33e8411060901b6a0f8f4b00da0ed47f54211a9463f9c146834b10f504d6a0f8f4b01c619f420894a300fe0a1c76181d500063f647f581651fe21224036821125e23fb43a186190b7a475ca5040f9a94601842e892f50cc63f847ee85ff244503de0b28fe4813b03dc7f0809d1fd503de144864107b207b497294ad1d7d03d631c826a813b0d8c3f6840524cd004e072933e801f3a0c7f3400b85de3f92002c02b1fd603d47ed800507ee101c20080131fe5001600f80252946002c7f980f7013a3fdc20b80c3250203e407b800b1fe6003c7f5941f0a723d2c00293730ed201b2002cfeb0a7202747fb800b1fe6001420b80f51fb600ac978801380263fb207cc09d1fee0bd47ef800b1fe6007c012941f1cfa3d2c1128fe2813b027417a8fdf283e3d2c04fc2231fb9027607b800b1fe6007c07a8fdb013a3f8c04f8fef1fd60bd47ef800f25a2507ca58409d9fd60bd47ef800b1fe603dc00f8025283e02747a5885b1fdd03de00282f51fbe3fac07c80f71fee17147f3827f050a3f8c7f09499108e46447f787b126e64b247e48fed0a9e3fa207cc0f901ea3f6c0058ff30a0e3fb4273800505ea3f7c7f585c525b23f9c30282851fc100167f580051fb2084c7f240fd882648da062c4130027141c1f6400f803e0094a5180c5292a030c2078fee801700a40058fdf1fce0a24961800b1fbe3f9c14480051fb206bc7f5848d01ea3f6c07e80fb25a2039c0148e7311121e3c9b98013267a01dc03c800f1fc23fb41d385bd1d7e087c30d82fb0d85004e01481350b7a0862005c00b05e63f9a005c0131fc63fac1408ff70b8a4ef40028fd9035e123496880e7026a002c99e42f380263f8c9de94a31e010a060098fe3000a3f640d78feb091a4b440738281295e1e54014807700f252a47f04013800a3f640d78feb091a4b4407394a500263fdc3ca802905e5004ea5280051fb206bc7f5848d25a21714a4c801285e701dc03c8fe11fda0a1ca5340138ff6004c1d340f585e603d47fb80051fb206ac03a8feb25a2039c00f802529460a04a578351018603947f783fb1fca4d9c3a68ff305be0d247f3435181ea3fdc0028fd9035601d47f5805725a20fdc20a841708223a8c7f68ff31fde4dcc1b1848d0a720e7a179c5cd1fce) (ReplayFast.packedGroup 6 0x18402e8e1091fb256c94b85eb0be602e405b8337053e02ec33380a9057e0ea4149429f80c224dc50f920d11f90a4e030805d228e45dc8b58f9b222a0a74149829f12d54a5e05c80b7066e45d2945c06100ba3972941d0a70b124a2a940c5290b0949be2539272a14746b48514fa982423ea2741c0611d0641021cac1210729499e02892aca49b1b44369892a8bb70c941938a588bab1afc35a86bb0d82176c9c385d48aef01742bb524182423c0a143c61d0c460a1ca115237850a1442912cc77083e326279dcb61065a296a26bc5f1070e135c38287230e4a3cea772c52d09012f2e35886b309ae3b922e4c8010b912ef65de8bcb094e2f02568c04900dd2b26568853d1591488e30e82aaa44313948cbcd65232d401e0398079200d140e28184132759481e0b89398a3730a5414e8be488a31b1c3648e0085a3114416851ada35a123424391aaa35b46b424491b8a40b110c681437f88c2010c1bf5099890a42624c6c081034e2632552c7110d860dbe22b8455005d069e1b781a6937f2a9455a8aa70cbe26fa8f1c4a709622cfa8e7c32b10993de65af8af905322c6a72cc03b1cb103967bc80c101c9471e3679224a38337947248e230946382a13ac1eb04ea08da8dfc6390b4208fc30f519d9566147c6e35191890e093a8bec0ab017e10da153c2a703b602728abc4b309622e8287cc44f093143ae35986b10a1a1c9c30f50c79b4a148455a50a1865a2dca072c0e5086d39463e48e5125e1422631f85ef0b7638d4866506f890a121c85050658d6a1afc2eb50619ba218cc5dd50578cfe49920fbc23f03ed396e72d93d2a0a32f6498193d2a0571b1c9204ff78faa208418e86ab24093fd69378cce9fe7146c6b74087a2ae021a7f8c411086d3f262f293769dc73b8c7e44fef883e0cf27f6c41507d909fe0019141124504fe19a827f20a103fe35f86bd027e03fa7f5c62f19253fa61168bde9fcf197474844039c6a4aaa051c07509de100c0514fe58a3e21327f1cc910a3e29aa7f0d46f0a4214745434fdf991612c46484f619b4218a46d143718b7204d41b84d2d9ec234b27eec5311db93f6e30d86c2892f113c7a18e7f092d189635a849a85db0bb419845118d6a1aec3608fba8307189428840fb81f6060a7ecc41f1b69047e087811f005d2bde0718af691f71b5447d480d894a20321dcc6e707711dfe206877e9f93147487c4fc18dae431a17bc62d05ed3efe31a90609e6700a479947c988021f22739c4d91ce50d2e188834a8a731c3c29c4b5587f62d52094c1292939173631d85cc9f73179ca484fb7818e504a7dac2b1280d3aa620a8ea89f6312149ae4ef7897e3bda7bac63d27ed3b2e2928eca81e7065c0794e0f8c6e383a7b5c63528593d2e039940e837306e49584f4981b23a5a4dfc6c9137d211631e884485d70b1c9ea405780ae0baa799c01921d53cc608d93dc9e4314b481546b78c6a1ada167c2cf22f93c5e2ae916e9de7035474b424f8356509a041c24f0105212e0dd924c8ec71acc3b1426f84de3ee41da83b1075a3eda137c26f10960eec1db8fbe909746fc1de8fb484df09bc8e047fb8e6e212a11dc1210475130626c8ef283e313043fd81f09e0314dc7b54edf8c7a39ba761c53714e13afe36f839b0b1208242e542b58e760ad431d85ef28a13af629b93228fa71f4c7ab4ea38256127a493c5eb124d3a6e224914a901b14744064e838c8204ba739c11f071211f2730c6c91dbd397e36b935f275e1cba279c51b02e213ca72ad29f0de5394e3738fb09c831b9c22384949c630dd49414dfb94ce3e62668c6470b12172257bc4110139223e162888e95330cac3c54a71a50e299e9d793e684df09bc8e74a178bd6467213bc73b04ed279e4f38e550c9a395a4f3c6450c8e394a4c6c3092802047494748fb8b1e279a0fac1f507ce030c473c54920ad228e36386c91ab516762cc859d04912226311861d050e199a442d4530d390c0e2bf830290f717b431d85b490b30c2c732484b862a211e16a86b50e1120de37f87288ff7111c777814709351ede1989146826b18dc09a47b1858a21b23b9c14309350df601f837d0ee60212351c5870d464d3430f417f82fe1bda3d2c4cf25e51d662558f568e9b0b24361470b8e760d42341c43d0da21d622e8c5d11e2d19e633c8a450646290a33cc329064a299a331c32d06562e3232cc32d064e2e02312c17d030606f4285460581aa02522e9c5ef0f4117362f785b481371fd43b0839f013601a22dbc0eb0a7d087e118821e8adb50e442585c88a7318e47a444fd8592069c9ce44719d9a0832213c3271d7a021a202c04d20dd03ce079818287ef0b0c16d42278e4e089c1f0cf2105b50f3e39c83508773133424d43a58c460e8620a938286db12c4973435b864e4b9a1a9c635285a4e445ef43518e1e3cc21a5c4e30dca1c2a1a4c73b0c7a0ac434e43058cb22bda17fc85d05b50bee1848e6485f30b24184929685eb422433a42f386560c8c53842f18a422a62177c08108264aba146c72306b10a2635986c105fd09de158835884df3ee41dc8fc0849b18d44e0836d0c3908ee2618eee844f0e141c6847719ad0446166811105b5087e31491e284230e1c23e86bd1e09083631f85b883db1e842db417f91021fac8cd417384620b14192831a81f31ad476340f78c7251341328641142d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c00b815b060d005e03184cd119e268c0548017128d02a6029831300c6133405488cf1346056c16b86b50d7e02dc00bc537002d02de030892b126a480c4f1401780c602a425080170a2a233c3e989a28153018c26680530626233c3aa89a3017602e405b85530a6e0ce48b94063936e233c02983130602018c4d184b11325018e029831300a6018402e914f069a45c200bc8e50602005a011c4eb05b5007e0938ec70d8250ba00bc8cf004623540318053002e0d5400f401780a60c4c46780a900a6270c05d806100ba4a2c87e82bb27960ac416e815b002d0aee02989c3017202a415d868706ad1b2e1e49122803f02ec05b8061003e154c16a817d0d8214344ec9121044643ea031c023119e018c46a80bb016e017400f815b02ca0b5c0be86c10aa614344ec8fa480c7233c011806300ba014c1898fa280c72844031402380be008c44b427f80be1772011c02300a6018402f830d0ec609fa011c8cf017602dc2a8844f11aa02e400f83390306008c365805313860d5a365c531119e268c029806100ba133418993bb229e1b2c45386f3096221d47b18928914f23fc49d402380a602e40548723114e008c15d831306b1008e05d80230c720fba485c535106523fe05c80b700c2017416f8339222a3e6c11190f291d718e430f48c391860b6a472c31300a523560e88052919f077c02948c38d82160a45fc523079d22ee2928f06917305ac7ca44eb8d8211fa00ac4eb002922ce194895723e122a631c872885271b3c459405380a60c240298003052622a418b89909153000c14989231152000c472895b12160a5419486d3225d22a600182931152248c369895b0c7a1bcc43b88810faa1faca24893e916718a43218e5491530a4c001898f12b6000c149892311ca4ca414e88810fd64d7c49f4577a35a42921a3c4ab0fa50bf63698cc285270bf40298159016e02a40f185670aee0bf4149892512b622fc19589cf00a623ac14e83470fca4d54994831713a515de17e88a90aee48c2454c2fd016e02a409081e30acf527475d453389b20d1693c86c11d8d0bf6149811905b61b048a5899285270bf40e9892511660a4c02986d3134612c48f4887f1032147422c81650ace106c2994293852626cc4ad829d11d1005e21a801685270bf414981d3107a268a149c293124a0bf41a2895b00be27b444b853111524ed21a2c95b0da6074c4d184b123d222043f5834491530c8c4a7475589c613344f642fd924a017c17e88b9115222ec3aa88d51186133444b92c70a623a0c7c588ce8eab1b4c379895b06561d5245dc8a912b622e449284a723f222043f588bb06560d1a454c8b912b60bf445488d986560782454c8a9053a235245cc2fd124a014c45c831711b123f604c806891b3014c4ad88d9065624dc0b288fd13da02e4054806100be23fc15f8209212244442449112926f289c4ad829d11fd23f64ad805f112e14c48a048b980a622e418b8a20917348c494d89b685fb249445982fd1172256c2508f52917322e421592309173116429948b3852626da42dd1f90d2f22043f593e68aef137c215853380ba0f542f78016853f14849374293862e014a13fc05f099a1a5a029c27f12b60a4c14f853300a6268c4de875911021fac8cd894480a70a7c02980b7015213342bb811903c514ce02980b7015213642bb811b03c50a7e14f829384fe014c14989d306031364090857684ff0a4c4db827f13460a7e02984df0aee0a7c08c82fd92b60cac19188b2853f07844ad427f84fe155c4ce923084ff12c44ad805304fe0a7c92691e911021fac8cd8946853f12c428e805f099a225c2bb853102023b4213fc43d0a3a12c47ab88771022119c939804310fe20642418557016e02a402f829f0ace09fc01c87612582078c0c38a15020e03a40758ff90332423214fd24d106509fe02f805d1ede12347cf4175824e2774a17405385fa014c1498fcf0006256c491817503a622e41958f53094209fa0bac2931f9e1b4c0298edb016e02a402f89a303c620cc2988119269615dc36086b502e9014e029837505263f3c0018301124604842bb84a109aa130c8fc89a312fe0a7c43f8449103214cc4c0430180a60dd4030805f0ec60a7c26a8f44853f02dc05488fc80a702dc054806100be0a7c3b1885b05260a7c02f8fcf00ba3b6c029830102d1014e76d895b000612844ce88b924620cac29084c90682014c4bf485b82423aec4ce81e286030c0402f80610ec6000c4e1811918de22e44bf83378a4243a214fc33700be01740b481190006248c02f805d02d204841498fcf0da6256c45c832b10b63e7413fc29f254e14c413f485b851e24da19bc00305263f3c49186d3094247a443a91fd066e135426189a3268225fa19bc2931f9e000c49186d3094247a443b88111db60cdc272897f03a649cc29088b8866f0a4c7e7800312461b4c4ad84a123d222043f5887f103202e405b806100ba13244d183370a3a47fc2b3916b1f36445442d834491fb0d940f1429f853e12cc25689bc853f25fc253897a85274e6c05c80b7252e23f419b896b0526179c0018061131248344724293852625ac47e895b0006263c4c2862f053e3e6444e8757278e19d214fc0610c82191c3228989209e262a149c0b9016e0cdc94b895b017602a42f69085057e0a7c3338003052525ae47e9082926f) (ReplayFast.packedGroup 6 0x15e2508392806300c49208cea80630b1499681270da63e0c37b91ff1dba3d6c43b88750c82192c298883b0faa47f43e580f900ae117422f844927be1604765942f02d60da41ba83210b5a169c16d807703d208dc0b1858d10ba1eec01887a30e8e07f497d82e5044603a42fe8f6688bf2e7c6b9845f1ae9117662a853d08ba2e846be8d7f08bf51342cc82830e91117629692771ad2337c5ce870f2841073e920897e8317027c5f4832324822fd204fcd531a86027c22e818b08be1d5425088a3094e223c4be81cf1b02125c6b541cf8c5e073c3ee847f0e35073e2588bd902d6073c2908f22839f256c0e78a9a92fb12840b784971811223e250809f06aa359c24bc523092d1d562508c79228a129c2918c7b092f151424b445f8dee21dc22f8d431aa218bc23f916488bf356c54e8755285111760e8818b08ba301ca2a8cdc88bb223c22e81d31b011176447897d031625ec198862f071e0bf408c845f08ba41c24bec1d302dd223e63b809f0316223c37b887523fa21dc3ea8527180a2f64943816b0a6214343609342911f31dc0c5888f182a3d4c675488f8dee3d6c7c1887710ea22043ea87cb0fd61b3466d8c0528620cfc87a829d05321ea20c5c18b142231da0c5c18b1912362c6b1888f0bfa0e3c9d49180911f0c8c1898cec8317027c63b8323031607440e98eb683170c9429386f710ee1f54447898712fa301c6b08b9b058a3e0c7ad91ff1dba35740c58d5e930f30146a88edd0a6247fc32087170dee21dc38c8f0d10ea47f43ea83250646149c7c18f5b19b644144c382c5173235346a4944d268208b46a290690641261e3888ea10c722e62447c6f710ee1f5429389871b12303c5d182c51f063d6c8ff8edd1b0a361c0c5c6410a6251348df8a0d045a02e4190808d02463e4a04fc9ed013e3224551832713b9027e0c589ed05e2027c45189cf13c626cc50f8a211ac2355c4478a9494431b342588a2103be3602510c2f10c5e1e4499d8bd91442077c6b74a2185e24c8c0b881df23ed287e17888a30c4a2f643ee87550e3526ce04f89ed031626cc4e749e39902321c3178f22939f0bc445189cf0da6287c16292e70dee21dc3ea8bd90c4a18bc6b089e31aed287e6409463190d062e4f6809f0316287c1938a951e9e077c54d4a1f83be45120c5c9ed031628461938a92831727b450886d323d221dc408809f18f229a463e88c90202062c18982d701f617f48674a1197d20c9c52f49ed83a2027a4f1cedd23d221dc408839d0a3213b42d28f22939f228c60a8c0f139e3f0a4d9c1df02dd18968178d70813f027c27589dd09d61892178c2f113662a524eec8a31ac6362c6ca8c17191235e455182f1111f18bc44749d9a6ea21da04fc33113ba276445181d31d6e18946c58d951642027c3178efa8c4b189469f49d98bfa074c4ec49dd866217f48dd816522e927664bf89c3071e10bc66d91a7236e0c8c91287b493a70a6419f49cf980e1464605462590ee228c3aa87a70c4a350a4e1cc79064633724decd79204635b2340c681282236224adc95b152926de60b81e117e926ce290851b1aad268e32d865d0185266696e824693271b1c98349918a36351a4c7c121269d2636275897a93172a4c28f8d4889d7521c2758c60931329f4630938519c12616056922a8eab1d546a54981803609021c9c52d1e2a11ec240844d089638a4933839292ff32041918ce481af035c15f497b9b163394a2a8c0e92d71af42ef495b9546129c54b422983f6224c14a82288007000c552436f80060dba168c00305a1255e001898c854f000c153411f8006047a4a7c0032111100e001840283eb000c0fa494780062bda425c00310952216001888485ff000c17f4471800611c2177c00305dd15f6001857c8b37000c2cd42278006089a27ec00309f90c160018304804f000c01340138006004a04ec003013907ce00181f2928b000c766493f80064f1249dc00325f924de00194009257000c73e492980064f62492c00323b5194600186508227000c089485d80062172491c003196923fe0018cd691d3000c79048e58006433246ac0032671233e0018e66914f000c581489780063a620ebc00303ad1f4e0018af48187000c061402f800600ba3b1c00323e51d563178d508d0f291c53e832d17051a06319862f174d189628c8d4689d70c8c1938a7c88ff148454943f18a42147454d43958da210f497391e910ee20443d885a524e50d567a68d7a867318cc3158ba4861b166460642f18a320bc2183d28d27164be2180c32519850af635080d705790aee090847e84ff1a044e0412d8bf616d205dcd632752362a05cc00306de4efc01740b780060fc2054c00302464752031c0e11dd1014e39c908a8007000c467812d134614dc029800324e22662030c43d1cc1017e31f923a8007000c474405da30e447c2e29198802f1b043124003802e3f3c4678063002e014c02f805d1346000c2418a1109ca1d6476d88770a3a10f4408846702020c4c0b44003802e4774031801700a6018402f800317a202a4491830d0ec63f7477f40a993462f44029831323f221d43e5887710221b4c76d851d0152119c21d86ab1fba1b4c001805f093e1b9c4c4820905c902a676d8101106614c413f82d680c7005c03191dd09860e52031c8cf0906005c4d184ab0006454c76e401780a6)) (q (ReplayFast.packedGroup 6 0x33ec4e98bb696f32ac428d8dba95cf468c6e24a1f943e28bc1968ae695872b0c1958d0a94e74f8c79f4a5194a229cc1968b7894a30c941938a5096ff2dfc53c832514ad2dfe193832d16fd31ee67b832b155929d62968a7492b325645914c798c9a47fa635ca231d5e2862279c4430a7a13ca617c4bf1c8130ae9e486c2952b2a545564c0d889e30325f3cc2b17ce30ba615c4b1095630aa629cf610962371a628cc53096230d24dfc65f137e146c6cc4c33986628ca61fc517155530ce28d8b24982b51fc5574c0f956214846d049bf8e3226fa513ca271b45015e1938056981b13347c84c0b8da21b4c61e4acb9a2a0cac5654af79c6a16449318af6981314b4093802307120e0447f4c07870e48ca4bdcfd512f52f9e2538c3a971f253c54b810d05b52dee8838d9c942312c465149879422261a4f1cb8f1b3919e633c89e31be91d2684d874895eb1b3c57a4a978d7e0b2c16688e51e0929d609390ca88ff11fc6e043d787ae2a5c5444a5394ea294c1938b7a94eb0cb41928a7497a32e44529832915152e46195832d17212e9e62884b118652e961928c6a97470e241c0885c8773307c28e8c18827704ec1dc412385aa0b74091885c815302a416d42d78152217416b4b6197460ca41918b6097472f9c1928b629743298428f8c1e973f33bc2908a7e973b1c648a44b9b964e147c5194b8f8a422ab25b7d1f911021fac8ff909f067d2d06631817319f52cd6090917a966330642908a6096072c8c2908a3295ef1b9c9cb459b8baa04e42cd40978ea2025a57ac6d10da630fa574c54502d92aee69b862d17212a96294823a95432e643168d4e80631bbc018433986722e8c3168d86953b146c60e4a97865a2e3a54ac51b1b6d297e52f8d910c5a2e9a52fc6290c622e92513c52115652886196832b15d1060e2918182943f0c9c1928a2c94230c8c1948b7893db08c4936427da5ca09f24f1c4a71c2927761b7850a92ff25fc6e149cf9b4614746e349c38c7e09aa13ec21904fa09924dec0ad1cd118968f18624936f489c7f849b38962129c6d446578cae4e0a4c8cc9d09563282003c0071a22129c682498da45e12c49284989a0b62aea469cdc30e2a234c5574947a6e24a4a378c6f116810d268788349128e09da1ebc3290656294204bc09710be0f5a4c3cb8f064a31b24bfc51d1b3d19e625584b11bc112f626c8f15097a3ce2089c3810225150e33c854312fb0c9c1968b6e92f7457c71248e7889e239a4acc51d164d25560559380911f18d432a86928fe30cac53747bd8e22112436141f38ec607ca3d1c429085a030a3aac37524e51d269d18df28c4b2cc42558b348b030ca45bb4543865619e229dd43308f513f6080934e89d30a549af44bd8702047a245c5210a322b4a23fc51d1b39117e9f88d1287e30dbc27e4395865650a21c9c99115250d6e1ba801e86430c9c62a853502e23fdc44c42f18062354a0c5c53102d900c61c99241006105b62239325097a4852018cc050726027c018816d0316350a0b6ca9318ee05b42908d4282db1b14787937508be0c9c3ea8bd902e2351a018cc050da60e4c04f80310cd61bdc43b88750faa47f43e58a9318ee0b1439e832723fe4bec172853117b250c4095816d05e20e5419083f10a3e3562190c1eb081606bc36986c506b60c8431582750fe61eec2c48d3d0f62122c09843958faa0c9ca18822d17b205ac3208d5b1af61894a1493410c02359c6c3844f21d6127a178c6f710ee1f541939431045a2f640b8816b058a21d43e586d305ca081439e91ff08164bec0d7853123fa1b142ab847f05e2148c286843b0d661af43d892030b12162c6c686350d450bc619386d30d8a0bc46ab835b06420e5431582750a861fc43de447f864e356c312942908bf1c4429186271d410e4e04f84eb03c2336a1bbd35b049d027e0e8809e86430c944d540ef87d2187204fc09f03a603bc0f08ce327e249ec66f40ef83a603bc04f832319c6049c9f883930986337a077c09f03a631fc9f8927b18f5027e60286d318ee074c04f80ef06423adc671873d23d24fc4298853510ee337c67087d50a4e0d568fd8f4286430c846ac93f11aaa3f1429885352532355c0b585271e850c867a9818b89623522077c2c50da61c5c38c89c3064625644aa8eb719c61cf48f492fb27e214c429a853b10ee21d466f8ce10faa20443e585271e8603bc172816b064207ac09887891e1a0ddc9e7409f9ab625fc67283551ea500c604f80311b16365460b8c890d8e18bc0c58aa3064e015c6bc845d0f22147c7d48d8288bb47f499d92870a6207f45ec418b813e49040c541cf8a6a4f420c5c03119da027c644818b1b16365431786c7182e073c111d141253214c40fec16b0b01073e6bc927b137a145c0e98d8283170c8c9208cec8063027c920803080af05c428d93008063301402b8031013e062c4bd81cf28aa33aa0e7c1210c5e128478a88c31f8a3c8c2ac8ff323ed062e60286d300ae31dc018809f23d221dc3ea8bd902d6263476e85310b02062c55081711aed062e362862f1ea6262202bc09f2482073c04f803118ee062c09380570da647a443b87d517b205ac7a98ceb1dba18bc29891650b0213a467041cf813e00c492089b6831749044bd4031813e00c492084ea81f30a0c2ec4031813e062c38b8127039e31dc19183250062) (q (ReplayFast.packedGroup 6 0x2e2431682e088cf1b4c8f48875102e21f440085cb0a42119c973868703222f42233c62d157606445c143f78da6082c8f4887710220fd4331829f1a0234542908467136204041fb429f90fa200443b88110da6172c290829f151751f41ba810115134c241064841971e210246ec3ab0c760d1c26a86b98242160c35c8996908318ec39c842b0bde21ac8569268901b28c447d8a8a875733dc369858b0c561bcc43b83ab174a1b1440682db058621b442088dc901b1b4c31586f310ee0eac5d2880d11bb319c640480d8da60eac0808ba50de621dc4088b9f28fa2032420c43d101b18ac5cf87558d5a330a331d3b918f90eae1a384d5024214a424086d306ea442467b4347868e47b45d286d30d8a47a443b887d10ea21fc4008817075621047f087551a22198c661862d172a29145c38b83066e06441ba915b1575198e66b8663101a1a1a3aacba50da60d1c8f691e9075621047f0887d10021d5435488dd28d2346246ed25b1a2a23ec589447186ea11c23aac3ab174a1b4c1a388411fc223743aa89639ab6330a3aacfe123da47a443b881112c60b6c35f86ad0eaa08324b1cfe123da47a443b8811020251f435648dd875618fc5d286d3068e47b48f4887710823f8443a881710fa2004408925b1b1a172c19b947d07c30dd408083e08b97337468485cb162121060909135108212445b74841822a358a248c543022b34dc99a811505b630041c6885c87571b4c1a391ed11ba47a443b883b0756337c6898e8b1a010eae5d288dd1fc21b4c1a391ed23d221d440b8877102221045b7862b1a5a339468392550a6e12441d5925c91bb1b4c1a38ba50242258c65288dc92c7458445d837522122a2246ed07d16dd0d1e1a38ba50da61b14379887710fa200446e80071b0a258c68c8d110c7e2c4c7e48d8092c73f8436986f310fa200443b8811080635844088fe10a86100e99a840305b61afc16689628807040408e810d28fa100a6c2cfe10da62e3c6b1845e971f4cd45c748dd868e2e943698b351b0a23748b08b9508bf150c6614347974a1b4c36286f310ee36447f083470f4e18ac22f8d2c868f33c43698d911fc236546948537068d36567f080070da61bcc43b88750d8a210c3564d918de621dc362812109b233dc489c3f71225363653e8a83150206445454d8ba0fa1e9a6c3ca31151e248454549138b1620ec4368f970876244a5d2c1d31b0d2106105884119ed2e365d28b8c9b134cd408882db0d7e258e16588e50419100e31f8963128a253c2018d0b162217944908d089b0f361c67a484199de210466d4d879b0e001c36991e910ea45546784d87803e33dc369835b86b644226c2c387022936064908d1487eb1c4429183f496131bd45e148b391662c226bec22d286135de80f8a4495ef179457b417582ea4cb41c281229aeb09a47e6826a91f7082447d4d71870a21722e5c58f04120e6e1cd85ca96c717bc0104511844a451a22dcb0303f629241ca8baa86c318f405682b3008b144413240158da645748fc88770d8a162c436836110ea18ac00a845b18f20bf200ad1f910ee213c75786d322ba3dcc022858b0c562d8c17e801512b207ec5b94d6f8a3e4592149d07f052535ae19f828f13852e56316862917292a663148a989ac718b45c24d61998651a43168b949ab718a467e4c7986460ca45b8498b970a234e1928c62846b50d466d40f18da6262c63c88d2802b47e443a87cb10ee1f5436986c5058a3e5493682350f620ba40788014832310f436981909ab347e443b88110da651a49398db09aaf4cd431f85b50d7e249265dc62d16cd2dd665d916506462dd2675c32b0652292a170cceb190106462c789b10736172c1708190924b4ba449245c79ca2171a6aad3350222253a54eca9d14c1296e195832314b529061958329148134465c48a831a2218b4a334b7d97fe2df261fcc3f1551045608a8471041a1afc0524bc1818e2f026a3c32320a1301e0658e588107031c04149238c52471a00fc923003d23762f78c06897b237425e4bcb8be22f2a69ec02b1e65332603a900688a31b1422842398e3e09ac11c8268874b0e9430f456d8dba15b20f8c6e303e110e638c843886db14741b64bc1807e3322414c1ad105107d622781f48387070c93a4ba98e72519209ec2c9027922565e08ba885d722541754d37a66a089a238d33508e12f068d89157096a2f024c4c989096212ac55b4d059a0a0c9c8504d0594da0c9452547f18fe20cb41928a7698cb0c9c52047f196fa0c9c52a46a98d521fc463348418e3250d4352884096c72a1c5c3832518c92a1e194832316e5297652e832d16c5198e3318a8699d72e241968a829087162c4214c678d52319a491d32d1245210e21e913d108531c66718b93064a31c2671c32906462df266bcb87065a2a0265ac32906562922546ccb517260cb45464cb586520cac52a4ca598fe318c1938a7e968347a443b87190e2e45749858b41064633ba63fc32b064629aa61ad0e322c9289e63f8a2688df1b0c424846f1dcd2dbe97382fd23d51d4e5b7875296830de4645475396822e1222dc6c50b16442422d8752978b342c61a8e07178a27b46524ac19bee147c56049d39eb6274a64ecc9d0a4214645324c9d985a146c5314a899512147c6944c8791323cfa640cd0128522a0a63fceb3181d31f69028d0093a7) (ReplayFast.packedGroup 6 0x59e0b38749177a4394312416789421b4c37988770d8a0484489829e81e3019436980970de621dc078819105c2129c0b383950c5236c20b3c06505c212cc25380f10da61bcc43e880102ce074c0c881290c7e1bbc566895b146e18a47e489211596119a170c09700ca03c436986f310fa20040b381d3032204a431f8f6108ce0cac561847d146a3f244908abe832304a45c7925b068e129c2598d4482cf04a431f86ef1aca2e3c7e48de50c4a248433c412982420452078c0650942025c0b3869101e204a40c8846706560b8422fc4a7154d0b8636986f310ea47f49518ac283230484461412983a603c603284a10da604a428a80f103220a7a078c06502521c640b384a10da6025c37988810fd60464078910906ea3b943128c491bc9059e03284a1012e1bbc31e816707ea074c35c82e108b71c544df42e18da61bcc43b82e1094e2a9c1ca862b1b550b8636991310ea9059e03284a10da604a428a816722720646840910902424e520b3c0651366128436980970de622043f588770faa0464078910906ea3b94a2489908253019425086d3012e1bcc43b8129053e18ac661832b13121b1409089128253019425086d3012e0464078862b2212330c1ba83231dca3f7a078c6d30de621d48fe82e10a661d22032c0970c0601940c8812901e2148436986f311021fac0b38f5b0dea28f20b3cf5b14ad03c6032812901e23d6c5e241298322059c301812901e21ce428a87150dde10e64df8711126506460328603012e06446ea84388323059c0328603025203c404b88410da61bcc43a881710fa200443b8811038a10e43168aa1175a49540c8837522b62ed221cc6d3196a330a0e2d25119d6330a0b3c60301e2059c38a80650da6025c379887713c6116c7b9416780ca180c3698dcd08bd019630180f1012e059c0328a270da61bcc43b87d50c7e22043f5944910224d540e286c5087232c454c8a6e838b1b4c7b0875480cb025c0b3812901e22e3c032925b0da61bcc43b87d50c7e22043f5944910220d1c21c8c8c82cf04a40e280650c0603c451340658a2a1ce47eb83311e263ca40b38064838b180c09480f10da6025c379887710ea07143488cc30656162c33b8f5b15bd19de3628843154d162e36986911986180c07886ac838b1b4c37988770faa0fd40e28c7b05fa41b42c58db702e23e52301c1d30251162e3158c928acf1a5c37941c58da61bcc43a88770d8a18ac17e86ad10861aa2094c0f1012e1b4c09481c52102162c2a185671985162e84086d30de622043f58875102e21f4400887710221f5431f94490b1651a46468c8b19322e3c92d8c77032232522c5c6ad0d5210e65459272838b04a407886d3012e1bcc44087eb038a10e42b3849185fa30d44ac8d3d09221b4c37988770faa1bbc45e80210bde2a5c19892e90ea625148dd83bf1e09159e36986f310ee1b143169251175a2dc421e926d0c061ec221cc1c5012e1c5c38c8b7506520c8c36986f310ea47f49a08b76838b046409480f10da6025c37988810fd621dc3ea86ef1b1218fc16d94490d7e16e41ba8021038a10e438a8959139e19dc9128c9088731b4c6618d591ec10716379887710221c640e29225087107166509273195504a607880970da607146e680152102117a00acdcd0252046436986f310ee1b142c582db05860054436843d150e0bf44ac83e3a1ca2eaa0e2c0f1012e1b4c0e2908106e618ac6528cc2838b03c404b83e3038a0dce9f98c92838b046436986f311021fac43b884f0c5645746618c3512b2071492482db06e6124662489ce86e70dd41b943e3812e0c8c649809701e21b4c19187190de621d443b86c51916210c646437385961afc35a86c10a4e18f4422808d10ba124413288a707c60dca248c711045a3eec75280c107b2222a078c0f106b704842b340f1812e1b4c1ad801f0922048408a80f11986198e31684c1a7e62dc2078c6d30de60d6c00f84910242045444087eb0a2a130407889d32339008e6008023071a23fa078d25b01e112460908490868b05941a2435b86b6048465286d30de621d48fe85832272330c83b93411b55160e369862b22ba0bf41ba851500450d6e04b86d306b636ac9f9852d02421b4c379887523fa008c1ba91092682330223ec6ef156e12b44ad4467944e0bf2201cd9b0956365a1fbc4a107360e1c260847d0e4e386a1cdc39b096a12b46d4439b9a8a12ac6a443478da61bcc43e88011b3e350c6cb83470b1e0e6a1d5c0cf00d10d1e6cf820916450cde4b280dd04d50b861708e13096a359a170c4ad268235ea14fcdc1095636aa094cc9313da2eca04bc6d3174a0d1c1d583f702521bcc43b8097172a0a7c170897d28510b866858b87203e2c4214fca8f1aee28c20c6c5191509025e04b820b0da61bcc31f8a7f031a16442dc837519de148419b8d190d5251a20c6c87d10020a7c33140978da61bcc43e880110ee204426f858308062e5417084670bca2e7c04b8cc319ae129ca3e818d2091119e5ca8467285220bc51089211721100e31f8fc908ce148420186639a32360458945cba66a4e8416a8383071621722c1ca8315022a3c5188d87094e1794a1e8a4505720a5c8b3412989aa14a40908583180204a44af88fe88cf342c684892116210fde46e8347075621045d2925b0da6082c8f4887d100221dc40683f708ce)))) (q (q (ReplayFast.packedGroup 6 0x2d821b6c01502ce0ee45d0927b0236306c368836d1e2a22ec250837522ba30821b6d1df183d0bf660c84b1183d0ade5208a5c84a3296c5fb416784a200540b38f2284a300545fb832317d5063686c8c3082cf18ac610401584a2059c00a81d3181e3ea45bc4167802a059c573818c84eb2b0428e852115b106360c6801502ce2a343698e9302ce00540c68b93056e0f820b3c01502ce094400f837284a3063400a8c7104ea1b4c37988810fd621dc3ea82fd16fa47c419f8251176d09d60c6801518e21b4c5c982b71985059e0c6801506da0e4c546816715ba09d4290851b1bfe3ea471642759b9a0bf20b3c18d002a0e4c1b686d302ce1bcc44087eb10ee1f5441d8dcd07c614541ca83f706ee148413a43f78242135424083750b5a1d0445943e3802a06341c983e1951a0bf21caca550a42146c5e18fa917a50e4e0e9836d82ce063400a836d151a51521b6c18d002a0db40b343778da61bcc44087eb16122ce21b6cce30da637341b68cc306e7368428e8dc486db373467193f505fa46141adc4491e6109d636980150de622043f5919b14ed09762598096831b059c00a818d15621b4c2b3418d83a6063493d8483002a059c36986f310ee21d43e587d5049637146d084b1192e0b147ca91f121ea4bec1bb8274831b1b4c379887523fa00546e293411b5d059e00a8cfa80f701fc03d8268821f12c47a940f182020474086847108d5025e46483e107390196290818c802b019400a809701e2074c1ad8dd50da6059c6614097802a019455280f109921b4c0e98497012e1bcc44087eb021e150c12e865f16461bd45d5425d8c761b4c37988810fd621d48fe873905fa18b47cc833f0c8219341478bb50bc21a52087c6d30de622043f588770f7e20ec6e68cb505fa2a5432f937d067e2eac12a825d164503c603280150da6025c379887711021f543f580f10c7e074ca24810f06b60db417e862919310db636986f310ee1f5431f88810fd6512443a91fd06564a8c53c410f8da6025c37988770faa03c431f88810fd6512443a91fd24b6201c7cc40f18da61bcc43a91fd00ca0054087869101e20d6c17e92a318e50d6e5528a26821f1b4c04b86f311021fac00a83f503a60d6c32f8c7f021d0d6e032801503a61ce431e8aa522621ab417e85150e520d1e1988180812f025c00a86d302ce074c5cf8963068e496c5878cf9214e163c32685c910f90d1e0b38097068e03c45cf4347a0fa0bf20b3cca501e3074c00a4097802a2a94032401580ca005404b80f10a86059c4c6908105f9059e0b384b5245e0bf4108c5150475059e090823b0a2a0bf46e68ef7154103c604b801500ca1b4c93d835b0de621dc3ea816701e22ec20b3c6d30de621dc3ea84b1175603c67aa8fde813f2e341918580812f00540328097013e03c40b3908105fa18ac3148c53042237046cd8b8f09663522108c4b50962350c5c7913082cf1b4c37988810fd604a411d8515021f0dcc17e40f1813e025c03280150da644d407884a1024204a477a8375021e34b4661410fa056043a04fc097002a0194369809f0656059c55584b10d59027e04f86d30d5a059e25081211dea0dd4094910918f5043e25084b51986356c67b895f19b6253c0878210812f019400a86d324f604641ad86f310ee22043ea87eb02ce025c31f8d892892451204bc6d30de622043f588750f9621dc41d834720ee0bf44ac836d012e37021b6cdf319424df483c90f4868f12c41a3416786b60c8c032927b002a059c8a2435b802a019493d86ef1d6e059e0b3806481e333bc04fc4b119e9005603286d301e247e444087eb013e00542a1835b21024b9c31693e714910d6e3698121047614541b692e70c5a243c1134015813e03c48fc88810fd6019493d801518f212440788663013f03c48fc88810fd621dc3ea809f06b618fca24885b14d50d6e04f80f123f222043f586d306b60db484092e706e74f9c836436da3f222043f581210b064f9c556435b994a027e03280f123f222043f5887710221f54377927b0232027c31f82e105b6512435f820d06ea322c1ce8c8e813f03c4032927b013e0d1c36983730c5645741b681670f690d1e8988d9b173a0bf204fc06501e21b4c04f829f8646324a078c6d301e2358c14f91350a864b9a14fc0f11ac60194369927b068e0a7c6774347931603c60788347226a1b4c1ad92e7161e356c92d8cf9126a318a1adcca5068f019407886d30dde49ec08c82db0d7e47a4106887706ea0b844088cef073a33ca170c11905b61aec6c4863f0a4e1ca4010873e853f0db467a423597c2229ca2380c28323261c97340f18da6064489a80f1194a064667b806524f61b4c0b3823519dd059e26693eb26f61b0435a8166813f49ec37793eb26f61b0435a8b41013e13340b3c14d093503c636291e91b1621da04bc62b1ea10196032809701e2059c0c881d3053e0b843169251094e2eb2170c09700ca03c40c881d302ce0a7c17086ef08ce0bf439c851508710b86195832919d6129c526429f8942048478a947b05c20a7c3168aa1095a2eb2170c32b0652291c2568a4c853f0bf41c984ad154e146c6d3419181e2019436980970de621dc3ea8191177a3d540e2c9b3132106460b3806502420fda0b3c0f100ca1b4c04b86f310ee37340b3835b03a606440e289e307c62c0a0c8c39508bd) (ReplayFast.packedGroup 6 0x87c71040bb823602ea40bc23f0cb11886195832314f5167e30f86210b3e0fb2145c6311bb100de01b828a870b298c536926d1501047e1c2811e90273f1c156850c81df09d403f80b701de00ba406c4171111201e521852116e5146628c85210a362efa3fec4f123de10fc6ef47f38d9e1b4c5d346b9809e1ae228cca4b0a32293a3dfc28f23051ed65fb943118c51e3632a859920bd1dce83a8dd68eab0cfc33bc6331709176e2ed8677172d1d4e6c9864d1b1d1bc636394588cef176c33b46eda3364ec43f186410faa43dc93242a5a15e0a92356cbdd1c9e4a9469a46118d5a1842059c5a101650e361c68d708dbf117463146d1a0ba1b448d083b1233d1b461d683b7235102ce05b80b300fe09d22e3c5c719351ae69f7809301564802356c325065231d2354ce0b00c2388a331c0c1201d18465c08323172d171e67f8c2917763d546eb445f9c12117c65345718e224eaa06fc0df086906962e386631c9d02ce0d280b70c2e184405985708d2f31e44c546798c32091a33bc32b14b119966ce86331755129e35684a70d51198e3178dd88cb351b4132411b8cb2198c700406580ca046a331c3791ba119661bc8da48c0f254c48d4603a3ce354a2fec4db08f61c9438445db865a0ca454845c98c5e48422e3c62f1ba110ce05b86550dd9098e72285371c3d004e7a484330026098a2d3d1b31f5e0ecc8d5458b8a3e36d22c1c6c720a916066e384b11b45060e1f481828ae3167c13a92430ccd15a66f3850c8acf0f9c74044f389e618c43178bb289e7373c3198bb889cb2f9472b8cd91c92317c4e68e0a89ab18ec2dc426384c609ac31c8fba895b259416e826b009248a224dc6d9263d12461bc8d9a83df18e40f7448b8bb6196453d403386260b74189803305aa1b0435a815b0ee5120616d86bf28750fae5568ab114922ad48728a6087c312045f141eb83d61fca1c9c6350d390dde07483ea86db1c3c2cc91588047089c011403383a2490401940f98caa03e45ef430d8caa0c321a6c47d06990d2614185d124c90a361a48f8c83df0a34439923704c500ce189803303de1cec1a8863526da317478186bf05960474a30893703b6077c0e483050c3a0fa429741ef86263c0c17e81ef05fa3c0c08e8c5d05960b3401985fd0bf627e431b81350ca227047f3865b03b60724061434da30e3d947d14349a2320ecc88e400f801e187a13ac61f0c42020405b4253862a0db2047d331069101165a786f1166d00ce18980330626011439d82fd26da0b5416e86c10d761ad4080811d04ea077c1ac8d6509ca076ca219237229e3ed4047825315f22bbc5168af315da1b4428f913684eb0bf41898275251e077c27281c9091509d617e831303be0d340ad8d6522e1027631e82b111aa0992022c09d008a0ddc0ef8275072602743f88f03020237548b28ae31c42382421e83e089173b240b44377813a0cec3778376808b0c4c24587fb03be01142fe9220808b317416586b50d760c4c02293a089170bf4a2f4439864e13ca022c63f00890fde682878a808b0aac0278e9728d639ac0568044813b027418982dd07ee1bbc0f7c1df02b6465a04ec09d07ee1bbc0ef8d6528360c4c16e8101210221cc0f7828d13864e7c6ea83750d9a4b9c8f4907b1a0907be1fb86ef283617ec18982dd03b6047416a82cb0d7e1ad4732877b0872345c2ef409d86260b541a683f70dde0b740ed941b0d7e1ad435d86c11cca17ec1f188731386144c04e81ee8067055c16e4005806a00cc00244818ae23ef223ec47d1f420ec47cf447d876a15a2238cfa723260ecc8c544678fbe203a1fbc1df07ed10e6a358313274218fc21c924f285609a222fc231178d10e618993a10c7e0abc1c883691d2e493c91143f786260bf46b284e51bb20fdc6b68d830c8a14dc8cc91950cca105c2a943f79bb213946b28645233226dc8f3918e87c7030499b43e1a48238242908e6087371b7c75e439589c61fea1bbc37719f50e4e1c98d691abe128c6bf439387263d642528e168727378c6fb437785fa375a1b6c91524690bf617e87fa86c310f44098e6085fb0c4c0ad82dc85c31b243c687fd06f2169c35390aa856f214432185c6854b36e428b8dc285271c5438c839b187e35bc28d8db484bb292428d8bae84a3323c28d8a6a82df33cc28d8a7e82cf28e428c8a3482372a0428d8d02822b122c6f5851b157903c628d8aaa803f1c5430390ef07b20a9200ac01f002a309200fc115002a03c400f4115802a046c0b781150d9a094208dc01f023600540e98b31003e074c00a8167056e0dda0b3c015003e059c31d811b171e0fd436686f310ee204460c8c1d04ba3012128c2511985046e0b3801f002a074c08d81291f5232ec54e8f2282df18a46134167802a007c0b380f181e22cc408ac1d3003d03c67d481d31539025e1918bf0803f00541b680970772007c5d04097802a045417e801506da04540b786ef22ca1bdc3138629197621dc6138c19102203c416d8983012e1afc1b08845183a08341708e9682df04541b680150dde0e4c5f3816f072a0adc31f8b8f15ee31445d3829312450e565b081191b110e4e37b801504a221dc408811506da00543778b610c7e0e4c1918bed012e0b845f74393802a2fda08ac11506da0054094837799763c8a08ac36d002a045408dc129056d045600a811b022a)) (q (ReplayFast.packedGroup 6 0x287c0969241160505f60be81c50a2a150c69f887711023f143ea87eb0a6208445988b9f0dea09741aa880684472a5464989e308ba30820e2c9530906150c69f87971f8a21dc440840b0faa1fac0e286770c661d545b88b6705220a6c988870317b1071669f88810fd613cc00a8c93038a087e69f88770faa24d4a18822d17be372a0e2cbf70dea2daa0bec17d0a2a08ec581417d8a8604b669f8877165226ac575411b80c204b408d8227038a087c0be81fd1e462cc449a8c1483fb21b449a8a5282fb00cc0fe817d1ba9087e36686f310fa200443b8061025a046c11381c50d8a07f410f82230f4e21b43f888fb14a5089e01986a918b9088e0199081193e131424b421f97fe2dc20fec033026a0e0c1c5885d18b907165818a1f00663c8c417817d952e317208dc121044e08ea05dc635061901860be80610236056405d848b08a2418486387ab1016326c38d875b276e1afc35a82c31e06077c0808b2f0fee30a49e9944f26460b941318641040a177a05dd0c70916418422893b7261a1904991853106621ab43cf80bb09be10ac5d485e9109a1ffa05dd0c709161144830871b0fba0b0c1c780bb111645a4149892305a641c441c831d03121814818411ba48201840be815905861b0408d882b1f52453208dd061276e122c0908ebb02361b1c62c8ccd1a6a088c421411b8e364c8c44487dd0a6210640fe831c80c34edc0be848b02b20b341658183218e07140198f0303be1aa44728a97020204d4145821f13ce1394030845f190e046a10dc36b20ad07160be8183276e05640e290c7043650549db848b0e361f742e386bf0c7616e416582c309161c6c98687dd0c8249944a7822d117e0c6c444429396862cec59084a51089086e198848b07c107164a291d08307056435f86c1071a16e439382ba82fb07140c1839d1e060564080817d0d9a1ad414983eb043634fc43b86c51e4634149048c8d26ea2a9a149c293056e0e760ef9080856f34fc43b883b1e4634145288a1f14a648244498bac85271c5442086648307056435f817d038a1b041618293002a0cc42a182cd059634fc791887710ea22048408b0316622e7c4f1845b10761f2c3f5818324ae0cfc37a88c304422eac2d6846320a50a9631a86550bd2014a149c6cd0c4e00542a186f30f2e21dc32087d50c3e08b40f087b4838b05f40ac82cb0d6a1b0492081210a86005475d82b7038a086c36686f3198621d45d08fe308ba0a4a10dc627061a13ca0e2c6cd0436150c0e282a51e45071637988810fd617e419881c5220644a4110833f11b90ade36083f6838b17e48d791290f2e1714595417d82b20b3416582b7025a00cc35488e5152e04d46ea81df038904b60ac82b7059a0b2c35f86b50d761b0400a81350f4218dc4728349050e480c00a8637025a00543cb8fc50c8214c4932894f073a0f9c05680bd02fa1434392852312250ade15b92410029243e49a8b66854b0a945d08fe308ba4a221f0c2b907c20a2c77e890e90834824420495b89e63c8a4a9c5431e450fae6e68cc307d6287a445c38f017643fa3cfc79f19fd1ab6228833105721ab444583e121da484c0fd8b96929f49944e0824101824e0a489c4310d6d1e7e86390610a8611443cf415985b6056416a479f965e1e7c14a8912928b30a464d86ed19fd24de14a913a926702ac9b74865847e0e921f0c8651ef109be1f0867d04dd000e4a28002854b2e6c89c82a503f60972435c63b0bde21aa253c4a70c41248e52c81fb15c124561958fe492271144487d21319fd237633b8bf7041234c2432d1b91a8246e4432488b95f22cec5af888b16350966194825911934c8437a48c3821a0474017469f85964dea304c51d1755117e42787a70d921a7c704845f0c1108d631e8234917b30c449a8dfc91670c8c94c488b8d924a923f9c7f322c9017e2e585fb00bd22263108c7514f63f9466247f38fe6330a436cf3b064a3192432c297172d216e1048cb890a318bc67b48459686377459d484395c23164717924102e24a6469a482b956a146c6df47a38bca50f2354c5e50ba90fae1f5832d064e2dc22c1c1fb0b050a9e18982a68b770ac431e8033056a17bc4e18e970b751a0ea20821a8cc33874700458f845a49b21fbcba327fd0c063d18554838b420401983a915ea3c0c08081c509ce163a15bc9f9071a04d210fc82b168507166f48af5043e47045de81c50c620c0210fc6c51bd247a443b887d26aa2044400821f25ce0fdc5bf8a530fe22324a3e82b6843f474c46486608237388472384a31c110186145811b1c420184704411b85161aa45dd821f023638122c7c6c50b1e07144c489d90de5163e8f4887d1002330c5bf8d0514a61fc434182b78b1e0ada3ffc4511a6a2c6c3ff8d0c90832eb43198daa90732e040fd8ccc905718940308b3a82cf059c28d85211665087e14b86430cea218c432884f1056087c4908bf28fff1ffc5cb482f905e2cb23ffcc031a76346c63a82c50dba162441c88928f3f150c52c8b971fca2f6a312c62516a22d0c2518b3a873b260c1204385870a49cc1ce8ac687a71ffc3cf43cd82e2351a06fc3cd07a6103406f428b85162eea152d14d054a44e2417c63115d51ae69f786b923e918863108a91064e31d221bc0ad086d1fde5628acf13fa2b6a213c51b084d046e31886c90f221fdc0308e1f1966) (q (ReplayFast.packedGroup 6 0x2ac15f4411847a09a2144cfab07623eb212cc29504b1075634d83ec836b02b465740c3818607540da8288814f1044333407f814e01fc4818977123624dc3038a24880b287451544039dae4d8413343f78bc61c1a160cb3b16b22be41608b5c87e7104c2a843f18c7e04d46ba42918a6a0a421f5c63f0b2e16e21f4cea70aca12ac336912a87cb061430b86791f090f4e318864707a50d2e2f8834a87c318c41e9d2eb265d0f4629b855f208a3df21d2c6470ce50e3631c83e9055602e21c5ca3f064e2c2a1c2c6e917be1dd49eb4383861e138c019436d8c5e3fba1aac7330be61c1a1a4c69b07e504960928389285d082e092820a863b1b1c317831c85c318bc170431d8db6191c29b8e84863718245d8430d8c063762182c6c721ad0c064d9840281e330fc078858a85ff1c441f842d3847e02e2168c639239a3a6c8a583890d7a21943b142cf8e1e22a2097c08d025d069e38781a71ed50b36182830084a31c4412842bba89a188c32d93ac856f0de467742b58d820b42089c113127d0abe2cc89a320bd0aae406861c8173149c50680b88537046c34c42938c66160a0b4d43702d24632148c537158d0a1e0138013043f087c13eccf711b22ab213cc58f17bd098e61e93f1189d0976313871710ea22048fe87eb0e5a1efc19f41f784fa07da026c04d1ae9094622482cf0979087e17d8027194a078410f4223a3362faa10fc02717ee34fc10f8875173e1b7c0b7421f804e2fdc10f80151a7e3c8c43b86770faa318c3da8797126a08b4320944d19f1087e57d86d3004e2c3c37988810fd64f9c51942118d7a1432106c62f1b8d07f61bc81fc8417012c45d41ff8b461dca0f7c5e90f1903c628b80f082bf2f2c26b411d8cfa1582043c327010d0436738892881eb4b14a1140a3835a028a077c719228502e60ff80b881bf12c477140618dae3c02013d345004e004c10586911a7e21dc03086c524820c4c7818c5d0596077c06f81ef051e03bc98d815e81df4204362820c81bf01341554027a80a4d14377801300c2082c0ef80ef055e46fc9b6877b237e18e40198f0318ba009c086811d0d6a1afc134922300fe194446185df07ca17d421a80df02ba0f42077c061237e18e4105936d00261bbc07a82650506009e0198f0318ba043408e80ef004d083655993751931009e06986b50d7e0b3430e80272552177c2fa83d084170184a0282b10e7618f434c93451eea10147814061a6da0182101c5d506d907fe03e80810a1d018628986ef1e06046403041fd89663b820f3c65113b905a632091e082bf2b9c5589375192d013602681fc828f164c31b86230cae4992097c52d003204949f7411f8aa62f5c20b86988237072c0ee830482231a8493440a982d206cc0a04013823604ac009899d00261bbc08d9335015207149bd8d570222083434f88e50bf61ad400a8349240503ee4d180ee8027046c99a8013023e1b0435a86bf05922a5c106838d01f600cc00a86ef094234fc3cb8fc51102190429887eb13821254792820b094e35aa07dc11f0592046c99a86bf041a0e340098a970066005407d84930dfa270207dc11b023e1aec0099335152e1afca1d820d071a0b240198015028e4f2c92d85ff0dde0cc436086b526ca19ac12585a305ba03ec297812f02aa41cc893910123561e5c0f38279008210242e2820307a6194a097c53109f604ba0a3c63f0cf61a344e08f2504d503ee08d82dd0026047c16486cd23d221dc408863f266a2a5c35f820d006600541c686c10d6a0fd41e780fb074a14541168165028e12542989481025f04bc32089c0828f0cc41ba83851de616c208fc11b00260b6c10882d503fe046c00982db05aa4cd4377870f0b2604d42e9811f08de124c02892530d66270417d814702be190421993ed093908460198f75056a32120ffc309002907f632c8c85015a092208fc13500a218fc99a8817023d004e08d93350026083435f85950b2e230c16d41f79cfe4d247a040138236004c095c0330626172a009c11b05f600543d08593025617941a4870f0c7e4cd412585a3066207f410881f700a2043436086b505960b4c32884ad0bbe3f9c0098f9b222a45bc879847d03fd08460fe811b287604ac00a834903ee1ad44f441f78e1e0434028943b266a07dc46186511092173c4e041fda69e046ca1d801506920b6c35a92030257046ca1d863f266a1bbc2fd805f07160e0c18482ff0cb2230c11f801482371bbc095899d02324fac189811b05b6005434f80a90d821aec35a82cd026a1e8431b88e5038a0a1c2fd81fd0a4e253c32d938283fb1ca40e9873e838b173401040a98d7e16542cb80a882570bec095417d8e7251e20b5c67d0a9e2702095c11b0dde018208dc9f90a260052030c061023604aa096d24113c504ae0be86cd025a00cc69f88750f9605ac43681c503fa1e5c16286e71f8a4c4417286410a6204ac102896b093d07165b8832d14d505ae0e28d3f10ee1f5441d86cd0422330c10f816b153a2cc45748ba082d71b3466185151a7e21d43e588770faa20ec5ec8797126a0b147e282e502d6190429882051e8609740fd874124160dd42c388ef2082305210fc2511fc62dc42278545098a2ba44498f91182908462798dcd0c662dc45b39431126a08b45ef8bb4838b34fc43a86cd14a2088c66184f31b9a324c10f8c20825b) (ReplayFast.packedGroup 6 0x956642901281e7056c88f80f304aa445c19f8f8d0776095c178812101e6447c17c8d6484af0dbc090825501e60cfc88b911f1f1a0eec6b28003006e3b4c08c803327420be48c48eb7112a404c88a92a524c23544887915b052a095c3f98b2086df095488b911f067e3e341dd811900664e8434340f384aa445c01b80f307720dbc88e8ad10a96139c7c680390ebe1fb42a0911b08264f6a1dcc0f304aa445c01b848325e61ccc916911d067e3e3401c875f06e74b5c5aa91188637065c85840f38dde00dc890831b25e61b8c39980f306e32b447c640f3a242447c079855d085e4472079d11f0906095488b83bb0976050c40d909321f21e1c079431ba23e095488b815702863e3484983bb090e351212ac03700a2446418d815b223e0dc4890848504a90dc60ad831b223e44641b7911d0762351424481ec86df103c9ed431b82b6120c88f836f1f1a44640908ee706d2446c071831a86df014401b806e84ab35141da8254867f00dc56840f3849e03cc858431b90e6404a17bd45d097109560378f8c81c70ed4070c4451f6d036e0a7909281570ffc1fe91251256448201bd119015602b40578897202603848878255015602b405780e3223a225c80980db1f1a038441a876f1d2a00da12ac25521c107b60a19092806f3e3472e803721c1079e0b18f8c82a7054c849403d807a43820e1c50703710686363862f0f2103de18b914680c71ccc4f9400380c612444ac80f70ef2000c14a8d3f11021fac9af854481ef000c031849112b20a5487187110a2a1c640d081fb08fe21648e483b9139e0cfc3f187e70faa1d5c07b87a10bc6135c323897e8343000c031849112b20a540d083730a8a0bdc1ef87e726bd068600180630922256414a824b21021c5438c899d0772096411685451cb625fc5ef82b9066243b207bc0630922000c1b98f550a89018e0e89080803f0c5449380328007000c18d80f70772145487187112102018c39b93cb08fe51c44e7853906e64bdc36c864512b20c540198123190e249c22a884f12fe3dec00f40f790b2018e01387788007018c24880030ef21c64a2a83b88007000c18d4063933a4202001d0e307aa25644e780f708fe18fc00183b900c63dfc084897e80c7000c1dc80f708fe0dbc388851521024f2c97b8959139e06840f688e500c6007442481e70df21bec0e1917483db420438c81ec8343000c1dc8959139e420438c81a103db13ac50641a181ee11fc1b787110a2a4f2c97b88e5034210bc0f6406380c60e420f6c6bf03d9000e07b847f0a2a420497b82c9000507b631f85b50e021bfc19b834c80c718fc03140038dca0dbc31f81ed02f6000c031c08d04d2018c135436f87d638d42f8924e83db1b9431f871107e20dc473585f11c6a0dbc0f643f18036023493383f081ef216407b45459922147464540f792b2273c38c83b901ee13ae29893cd09231cc467a40f78772273c4ac833109d625fc2d180f7237a17ac0d0842f071e46d48d2841f092103de1dc9081139e2564275897f0db21c542a9889d0eae151407b83730c8a19d414e8cf481ef0b4c03180f68aa7273c8408f3f0e5a0dcc32082d300c651322a2c7150a3a156c7678cee89d71b6481242d38c7209ac438808d05a50f5618d90810a2a51c41acc6bb207d0d56370870486331c8c0459456858300cc6aa85ba839f1b640e7426f8632285a0e6cb571345046e8b9916b090a45c2043c6410e721614137811b010e1db494680330a5613ac29181cd19c22c3453e8ce718c22fd40b89050839b14ac0e68a9f291629a20e6c32b06821f848fe8f99257a3042043c11b006609bca0287390b0a14ac3208ced1546021c6fd8c16810f1ce4a02811b04de00cc67685850a562a8c2918d7906124a3c08080871911046e0b083d50236501439c85850a561c9c320869d10d617cc2f481df0612073462c8d351c9a333436e93b0839b2ad46e986d50b1230a40e68a670e59073658d856d18e9046e16a87390aa60b2408d81cd256e0d6208dc2c90e72161439385530d3a174435a83550bd20584a02852b0a2a4a0431085451cba240c08d82c08a8b0b2c2a2455382c20f5633f83d48a8b4c5c2a2826484df1ce4940855304de05860ab816105b9154e1d487390b0a1c9c2a980db290a05849cf455382b213ee1d4803305920cc4144c5a709f60a222a2c11b285509be1d4838f04dd106620c90a28a2f14dc8108fc08a1f1b3c94144fb877a0ed48d442ab8556142a272c033066111be090846f0bf9137e39a8df889af18c499744c58506499225ec53d1a8912ce37085f687ef1b841fb44ada4724d02255c6e108eb179c23a44a78e661a5223ec6d914e60b9223cc64510ce4a8a237c6c124f9118e06d8e78800b0014034445f9ada360c6768c890a6e397a0bec63b02f9037631d85b92432037434c40bb817607ce4ce80f8834f14b478a93a71dca113435c40f9804e005205dc0f9034e02ec2cc86e90e1e1d3205dc6e90b32268432a84490176166438791bf025e07ca07cc0f90b4616647b5865517be0a0c2f4845f02ca4fd222fc52d0bbe1acc29d8479111a23a21f2c3e5129d0d4e2f483530dd203e2182c43d060911763d1803288b7147429b84a3211e3f02219c1fb160105a643b8875104247f40b442bf8f0e4b5c2468407291e11b205ec0bd057d10668378576857f))))) (q (q (q (ReplayFast.packedGroup 6 0x28485880eb00ea020c80980370496020400e804725223e3487085ff00aa0bbc136823d221a07a411b87bb0e8e0d7488c408181a6445c209800120b2028485880eb0106404c88f80370122061c44387810542068c040933309ce05dc04c81ab0a7e424c07fc14b1f19020631c8503082602040008037059e0bbc0db8575047a44543e9834f0c3e09d42cf856901fe0cc2069c0830096404a050c0d32242141c0de80a1030e4b32050c0a1223a447c06991210826141c9c191170002416408f909301d2221c3c092d726a2446208fc0d303864482069c08320260664041901307b2028488e80d3018b3e3406780668143020c80983d9006e3b5420680a122420314280811f030e034c04887511f1a019c00e80cd07de443c31c8357243a3ad208fc0c50a02000478a8ed5006e020c80980a12242103488f83d920b2047c06980910ea23d247c68067003a445c14380cd07de1184562910f0c723c74a3892ce823f020c0cc9012818b020c80981992551028628381bd018a00ac9004083a23e0204000905901423e340639119076a3edc09890b1031216dc0418011023e445a098c0a11f1a447c88c83b51f6e1d943e087610f5e1d7c96b83d90292448400090590a0e04c42a78333222e120c230835d27120e8c25c837f0812143a098c3d90142052489085071f1a447c88c83b50826031c88e8011030e4b2c922815d2125028688f80012232028488b8131223a0ec40ad40a1a232447c0a59093075a44641ae800120b2118401d8489032e4e240508376832f118401d91510fe9056e88c911f0002416488e80110196061c0c490b10296424c0ae841d224215740ad415d8aae056c8908507040200ac9fd415b87f60afc5ad41499f1a031c033d11b223e019c88e855d1f1a0ef41fe800120b200d401e4067800241647c68035006e10340338431075201a43af92d70756057488f4067a23e000482c8f8d006a056c033875f25ae05240aec15d222d0526206800106d2153c8eb8f15032e10ac0a482c72906164c1c74197806e1dfc891415b9f1a00dc0cb815b0efe43f20cbd11f0002416401a9117077601a43af92d702bb3ec488c415b829243f20a9c44500d105267c690e1006e19ac347867d221e397489280cd04e650643b387c726320a8c809824b25c503ce3d690b08023448c0798011006e39e2083c14f223d004688e800120b200ec88b8a151cda3e343b7878500220edc0834011a23a445c736876f0f0a28547c6800120b200ec0088107a23e041c000905901d2054a008ce6d0ede1e140658461110e00441be40f38002416401d8f8d051a03ca025c0371d2e02041b481228013095c004911d081a0c0a004c0091f1a130c0a4400989060da488c804b0196000482c803b00d20fec3af92d7073e004406d8009248e093c23690b1018a44820a4c3690291012e1b4841b22320ea41d8828d223e012c84a414980960e42041c00120b20624075875f0ec20a84995808302ed051620686cb0605020e0009059031200dc0d69121222a104c46a88cf010504c61b4804b0786280a08fc4e70a9d02ae000905901d6101c242882909ce153c88b803f9f624c14443403d91f201a2000c1ed0262445c08f911f006e00041d483bb06e1000601f8001006e02ac8908573223a055c7c6803d04a902ae73b90b1023e447c8c892470eca0dbc01f80aa8263047c88f803f00024464098911d1e92404c0a2911b02ae3e3407184850ae644820a2c131223a446408f911f24323e341da8131223a48647c6836923ae00fc7a49013223201447db87650f82051422c8ee7072e0f043d04145823e447c0008557096e07b2098d119023e447c01f8037076204c44048e95190a404c7db836e8263446408f911f07620fec0ab8f8d0002155c067842281573edc19f403d823e447c1de8fb70ed21fbc3b0932b018e00042ab842307f2446c040803d0156443a08fc15d1f1a4464098911d051a0fec08f9117019e00fc0008557006e3a5c80988f91f6d04c62bf8000823f00042ab83b8807f00fc1ea4083a21a020c887403f82ae00fc88b81870002065c0e381d9216207b40d5811f0ae615fc890911f23221e243c9942509ce13bc2a7911a823f3e34063805500e64474098815b023d04c67c680c70ed649aa08fc1ab0f0e20743be826d05be0cbc88a403f807e031c1b7403f800200fc88f815d030e3e3450a857f223900fe0f68131007e061c3b89247049e0c6a079cfb7018e237a000c119006e321400080f3023e3e341e59122823f404c0398001028a10341e2911701e60ea401b80551f6e031c3af8e9525ae448c1e4911f22323ec489084350d0a1a3c345867d221e4494139840926264e240d48483023d05161f881450292447a0a2c3f1028a3e341e2911722360d7c00080f307524464200819f20263edc070875f090612143f6912107b6103c0e0820e833f067c17c43f1a236000407983a9006e424c89183c90796447c88c8f8d09120fc4070825487e30f1488b818717820f560cf9012878b03cc00083ab8782448a000d11d0286424c000815b87f64462000c15b223e0004098c4892231000688c8001035639dc858400182b6447c88e80f307520004098875f02ae0eac7c64131a5ae1e1c1cf801102610ee601c87690fde20fa1b7c1571f190cfe80982f9806e321212bc3c52245) (ReplayFast.packedGroup 6 0x34e37a8329114a1f8a066c6a1212d011e3418046819738d424087a1009903263649212818f178ca1e40c5862e4faa055c7330bce18d432a8fb9291a1a52054c31708dd02863208f7681371b8c39984cf1e35026632391c2812b14cc1434083870e020a044c3d10e2a0e92043c29d288902162f8938e8107179470740818bc60d5203ec6a101ad01be2f68b6280db1b2498640698c9a23ec9e18f9880b708c412c4019803221ec2f6873900931ac42394019a4b6004c6e981df0396006439c80490af615e42b580870c761a4c2f7801324b604fc03440498c7601240b1816504660b8a024c7390c76496c0098dd303be072c00c80490b0a04fc02d8043110a17bc034c0690da2118c144405b8e7206049e54049802615cc0ef8049029a0c2424e8331083236ca024c01303be006492d8dd3085601a40ee863b00b601bca42804905b101a63a98ced2916322202dc1df00b60bec198405ba2e245ac1da8f9a8033006439c89f90c760a6c2c9863b0b7216d445f816a80a7004c6a940519f660ed48d7401980d2016c2c9870f0c761ce402985ef0d1e19fc06e806d0036006409a805104364f2c1fa82db29024e0c16480bf07c6050417184fb08323512036c0530bde00cc31d870f00d2164c39c85b906d20e4429493cb0221014e03485930c7616cc036805302fa0e82036c63b0b2616cc38787391e8e520a034c9c10cfe1e82033c86f1f7d018e2888f9a80b7132417d85930c7616e42da870f1dd6016c24b816a80b7164c92d863b0b721734019805b0026374c2da870f1dd622fc4cb8159028e260c1f2833709f635e46768c891546305c1e68b2080b717b42634045808a2c7a006c6d70a6e003202ac6c70f56264c4058468809710fc0b4404784120002021c9f9016201fa020c73325e500fe3178f09007b1f8c624403b8c82471201cc683000100de0019212806b000c79140258b120a4a008c209185100363649322800b2fec69189211a490006008814b002244647c68001076a041a000c00120b200d40128187001a001488d911906c6038404d9013258206640794025801a004488c80052236000482c8025223a052c7c6828d006a033c0a94025801a0044002911b22320d8c000905902963e340a78035223e038c1da901301363d243d792b3222d003600881b32232120c01b911f090a448401f8039223200dc88f801102963e341da800120b200d40d98483000a446c20080cf007a01a42518761258200340a080e70215003688c8037223e0044012803f02963e341da800120b200d406780690ebe1d8499587ed090a4484241800d222e04dc01d801103664464002911b0002416460390b1283a1f2201fd119006e447c24291210022001488d84010aae15cc88e83b101fe00f60009059006a033c01e403b9de6404a01bc14f00210096008814f006e120c0008025003200ec0544025890600440d9803b028200a4012802b05ad00ee000928e806f052c008d1192126004401b848902c6447a01bc00120b2424c0748005223644641b1840100b601e401b878919aa4cac3e483dd09ce17fc01f912109de42c402081870332404c01d8085019202243a2910f049607941178243221901060d892cc807f4464002911b06c610048498043074e00dc3c48cd507ba17fc2de803f222a105c334403fa232001488d83630802424c02183a7006e1e2466a83dd0c9a449201bc0052236446484983630802000482c80e900b601e4099846d049e0b7c89090b1222a4384020803707ba200c3a381e91d3a443201bc03700fa1f4c002803e8087000482c80e9000a446c1b18401006e1fd43fc8cd5248e0f74099846d049e0b7c89090b1222a01f43e9803f9d3a250a008d0932232001488d800120b23e3401a8043002200fc97840118086000482c8f8d006a424c0748005223644641b1840100b601e41d4828d076a447c8918213224a004489081af08da1d2c3c4878f03ca33549b983dd074e17fc4a1864f0f2a0334063910f2026097c1214011806e0042021cf8d21264464241848d0912448488f81b70ade010c5eb828c808715bc0db800120b200d4002911b22320d8c200806d223a033c034875f0ed24b5c3f687ef282e1f241ee8043084900e65eb911c801b06dc002911b080200e4067875f0ed23a3c3f687ef001a1504a0180438c86139c2a69124807f1fe49b992470ed223f49fc40118ae61f42005c5e700c5002630c8184800b00fc0a2911d223200fc06d83fb007e00240088005222e002c7c680390ebe1e1c74a80cf00aa00dc23691210ade03f417790b104da01d40d593128023000482c80e901b5002e0b1803e8013001488b803f00121d7c01c81e68013120c0028373222d001601f800120b2012c80980092232010c88e80110196062485881631f1a0a34002875f029e424c15f800b2241010e01f840d077e0c0a01fc0832026019c02380370122010c890911f2232000482c80a1216203ac0419013030e00fc025911680cf010c89080a12162020c809911f07b200dc76a8f8d00ce0314066911d221e103488c83b50102061c0d180ab0d12516a040c485000241647a48287222e118417b8fb08087104c0009059014242c407580832026447c01b80d3222e010c04a809310be061c00e8f8d110e16dc1f687810132139c47040438002416406991170086)) (q (ReplayFast.packedGroup 6 0x4f020bfc07100ea01e403b841f12f2250479a87d90fba20144508eed26823a344d7899b135a239c2f582ae82fb3cac4998cd282eb01d403c8077134a25744a08175133d05de03a807900ee25cc4a689ff02eb3fd479a417180ea01dc99d817112d23cd44a44171903e01d403c8cce82d706e437185dd093e075405f848e82d3252c79a897082c701d403c807712ba26d44d78eed10ae05763ee815b9e6a25020a9ca090f7248020a8c24705960b6a097c9ad00ea01cc03b8fff19921dd43a181279ffa40342e29004821f241436c910a81f324f448e929d11c5037e07e9321195102ee4e288f6816f0c9c18f408d85fa26e2003c151004e001c0468b9916ce2ec425a84c11709023600385a30dde0bc414380f901be009c996810f0a5a0b3c31c86ef000e02dc046812f041614ec088826b063224a40b283e71d961f4439f868d08e102de14386ef000e037c01385a300a203e4996810f06ca02ec25a888d0f8a18e432880b70c3a188c320822d0aca33c4646926d1835043e22684490896053c097802e8177009c06f85a30dde01448ec86f310fa20046d48c1f01763afc59340bb804e0a1c07c80df0dde14b41678dc301761cfa06fc00301be054c00385a30062043c1bc84b101be000c83587171ea60572087c0df000e05446a18c19021e322c49a8b22821f12d460c91f911021fac43a87cb10ee1f5436980f90bfe367c0878da302b2322a087cbdf0b1e322a06fc003000e009c0a886ef1d6e058c67780f9050e009c5c2895f17ee336c31c86d301be0adc0fe91e9087e41ac678887719e61c5c31787d50a4e239c2b38cfd114e318c6be8264800f009c01a810f024e001c0ad8bf910ea47f49a0810f02c7009c67a412781f2049c143415b804e00d4678810f850e043c07c812782b6049c143415ba65a0b420acc32323e243d462487a8821f00d436686f310ea47f4087830102fd043e6489341191900d60138151006a33d45c28bf700f633bc25886f710ea47f4631928718aa14c46798c0d19f224d45874035850e29d40ac8151006a009c143815b021e367c60c90a710ee3f143ea85310a6a36642938f431172322a087c4b1021e057637b88810fd6088a087c4b10dee21d48fe828701f247fc9438c550c8214c48df810f0646323c29388e70ace02e464a808d1f06044411a8c9882b72d9c5d58d3f096221dc76e87d50a6214d45d785271e861a5c8fd8b70806b000c07c80270b4607bc01a804b89e61a5c791403581f207bc2cc81590c7200d431785811b461bdc0258edd1b7a14c46064035806a03e40ac86390b3234fc43a91fd02b614d402592a082b70c8c5f592870a623034647415982a22ec403d800302a7054c38b81e082a73c8c1918c9082a30544920815282a305640a8815302b645e41ad93f482b705643198c63064a3c8a093c12709b2069a0acc32903c1054631986cd0496150c661815114fe34fc43a91fd02a2056451d8a2f02fe156494a41599a7e22043f584e91fc5054e01381530652234a0a9c6cd000618cc6614151830e0a1a028c1210986054c24e807b088e263c0a9815902a23e4419882f10bf201448dd415980f6263c93d9325128e052c1a682f082a706dc9928f15249649ec0f1407b888e01ec9ff414f805a18e42d0823f029d01ee11d8381088e39cc393847700f623fa0a7c61f1fda188a0a6c4531855052633e80a6828f07cc1434145897a35e20a0cef9242502d605a857d2435028658e8d51052e4daa044c01f0bc650fa041c3231099018618b8a16801b0184256800c80c30184193851f0a6e020c0a3808901424a1c44c813304de372a050c26f1846138c18740898a6e1b5c39783270a3e226445081330fd6466c67b4083864e147c04484ad010502260c38089003e0182041ccf719b62144363841f09521d3a006c0610a3e061c00680890106336c20f84a90142145a041c01f01110036030814702be003441e8d9e801b0184006815f0b464d0445087eb028a466c6774061864e05240a08061028e374c00680831b490036193851f0a6e1b5c251814d106222642af872b0cda00320a6c811285249cc3138e3080c30c9c0a4851f0cd6155c6a9830d00c1050619381490a3e14dc33585571ba20694363831d02660e6c21c8dd3106230a46df800d1b4a09446a9830d0281052628f853707d1020e0a383270a3e3f4c0a4817123963104411864526aa1d646e980831bad052629b83e91b7d051e193851f0c8e4afc18e8899113620849aa91cb0eb2116c0a38dbf1ba23f4c6d241478c8e147c193831d257e226444f881908b620848e588a10fd614dc0a4814719de36742f8834b0ac60d0c19886711e5a1e9a0a4c145028f057c59a8db6828b4b4c6ce40898dae02246a68647276200cc66d40898112147c20f806189520182044caaf01122a4a0a0c4a90abd02262548088827f483c25984de826f42a405541338d8e21a202dc62d00b504c60378d56823f00b41754089883e1b5c29b8088819b195406641118c72104207ec32901f9042e0dd923c820f0f1c19b40ff8db21bb207ec6311d8902ce2cc80b281ef4bb444c85a521cd03ce18b817481d70c5c42340e98bc618ec9bb40e7866203da071c17128e63cd2070c5990c7a418a066c5990e6618d42f3888f019a1a5206ec20d1b81036e2c981c481af3504724833d15c9) (q (ReplayFast.packedGroup 6 0x24046807500ee22d479a88b6805b00b4017c08d12b900b603c80771dda215c3ee807502b500ae3998735141d00760158a29011a25d400488db0656254400e87d5007a2402015c00911b602344ba802b14263ab43cc933b005900ae04689750056280400c8a1b00ee0fd4480891903f618cc12c402b8056209c3ee802d803a2542015c00911b6146c03a80791d3e13d427b89d50a62110c0b689ee80531344089401d811a25d403a80771e69003e194807300ee003a004c9b9011a074c004400f8c6223ca004c00f0616003c004807500f201cc816801d2191003e004833100ea01e403990d1033240d2004c00f00ea002429888590052242449e891f064a2f649ab928680532164198802900121074298800f00ea01e40398077005603e479a910b0fb21f6c35286d920060f7c40a84f904c203f449693fd127100ae03a8077021e241a014c009083a01d403b8029066242da014c07500ee0c4485a401d833a4be2004c01d0052067400492f9062e0cc403b913e805300240398077203602e41984009803a003c03992c50eea00247e5802902a614244cc86e1135a00ac81e90150b8a40ca015c00f033a0542014c01d033200a400e8fcb00e640ea014c61b001e00243ba801d005e00b4033802b001e00a40bc917d02ee01ac32389ac80d71b847ae402b881a186c0048775258a123c01586e10bae17ac21b9422805726b42478029137a03d437186470055019e30a800f00121ccc03386950be601ac0da93fd0b8501ae2f9937080cf103408f836a805b186c007806b0e661adc120802d00ce0baa035c06b005e1854007801d0572003c0148fcb258a01cc038808b012619bc813819b106d024e01484cf0055022e03980710aba40e2038c073206d01ae0cc801c805f00740078615005e066403592c5033624ec1cc89bc80d700249628073208e1574825819b0e521bfc826402b8a6e27aa00ec00f003a0024007801d0056091412380c1125d00ae00e800f00ea01cc03b86150c3601ac8048eb921be00ac04590dd00e20af4861866f02ee25cc4a685271e86442c36b89ea8117186c795809310a61ccca44898080d7007430a800f0eea01ac045827b212d022e045809f094e3caa04fc07500e6402a049c40d1e5603642f98430811723dc007807500e6022c39980cd27ca049c4d6408b881a3cac7c085eb025d01c639986990d6e4da2015c00f00521ccc4fb802a80d7007430d8615001e022c035802913ee2814363802a80d701ac03886990d6e49a2038c1770a6e149c038408b8e4a1ccc014806b02ee14dc038cf4313d501ae486895d00e601dc06f402980ea01cc03b809e803b003c03a807300ee3d2c85e8029003a024c85c806b00e2022c85d855d013f25b46488911141e3cd476080fc80e301c400e406b803a003c399806a81273cac20686350b3e187c293821080e301dc03a90c11e96003c0358f2b057242e4859866f122e25cc14a8b2c80d718d49fe90870b3d00ae03a807300ee25b404f8c911222281479a86330fb21f741ef871b01fa14541a88a0e803b01dc03a90c1003a282c322864d216e283c4d690a90661007603a80771e96003c03590b900e2157485d80d5012600740b28122805301d403b90bd1e96003c320802b0e663cac85c80fb016600a207dc64100ea01dc01780b38aba42ec045c6ff217d00ae7a588f7001e00ac30993e4805f01d4039807712da32444888eab1e6a1b543ec89ad07be033407e8a0e805710547a580d5012600741f7402980ea01e403b896d192224445058f350c5a4c54305400f8052022c0078cc900e601e403b901d206a224442540298116003c0398079018233247e39034801f00a4007808b0056030405f8335016600bc0dc81530e1e0432015c02b0167022c7a5807300ee39ec00780b326c60cc408582a90dca0d22059c08b016500ae014800f011600ac37186e5066200bc0dc80fa8057003c0158ed7005e48f424781530e1e3f6a017c08b00ea01cc801402b801e28243878029001e022c1f681d5005600bc0dc9409021b05ac07dc073207640cc7fd848d13c214d44ed402f811601d4039900305da4002014c1b7001e022c1f9923f00f201cc7438cc9240248f428280290d861544039807900ee407406084170b3a00bc4d640b980e601dc1889018816701cc03b901a805f3a2410c9016801f022c03a807300ee003c7ff8e392005003e045807900e601dc0bc800f203a3b5c81a400f8e22149ca38841d02c6003c0458071005e04440fa400f801e2554017c0af015a022c31c8527021a045c05c823f04d1003e04581790c72100c007850900e601e481a400f80e2022c388852728e2003c31c8179022e00bc05988eb0c3a08f41f3810c816718e41348527059e01e4039861b20861c04816402f8c7201e40398077039a00bc80e8617055500be31c83e71d52487c133400f8c7205ec0bc80b301f600bc135823f237e1a840e6800e81f718e40bd80b302f200b407d838c8117022c31e93fd033223dc3998edf000605d40b8880f133e1ccc03a8079199e14d440a889f02fe2584943843f060e247a0bfc07500f2333c41387dd02fb01dc0ad417580ea01e403b896d13e232446cd8f8f1e69022e0ba81990a4e26940be89b50a4e022c03a807900ee25740bf90db2172434c12f82851dae0ab440980bf05a6) (ReplayFast.packedGroup 6 0xcec3db80b700620c5c00583230676039405e9259244a45ba040c03b016e00c403c8317163a000c0058d51053a05049098089114500de0508d51007602dc05280bb163a0a7401880c700f2020401b40bb86462fa2052c0a11aa22d9414c832900760cec01882b900f20c5c0018140814300c425580b6807702dc018803b0142354401681371a9618ac60940a1806218bc3188d4b018e2d9201dc717067602dc01886e10db202ec066868114be178c050803b01490336018802d026e0ce205dc0b7017600c43708d4b0c5e11d46a840bb818e00c205cc6c70c664e9205bcd4d01670bec0188b1d0b7a00f417d8c04815712ac6a84053963a014c31f8d4b00621c7c39394711aa218e401982fb015602cc14e8ce909362fd2059c05300621c7c39394711aa218e401982fb01560a741108c6119d22fd4162847c81570bec02980310e3e1c9ca388d51015618e431380b30c8a353a059d39305ea218419191fd1f322fa2055c0310e3e1c9ca388d510c7200cc3138ce908f22fd2029c0530066336c5cc86351a9e2c740558d4b18ee016e0fd805a815b01e401840538066014a055c0330e4e1c7c01891c900a70ae405082fb0066039c018c0531aa60bec018409b80220122048c52b059d012671a84810b6a1654461402d805a17b4129402d90b2012401685ed189a496418b9174809f0a4456440498bda1ccc31d869501d21a7400c831700ee04749a3402d8e6600440248011287500260d7800880230bec2f785ed012200840948983002219ec346940d1386013c74b8f25015a09341244011803217b42f782c1002200840948983012202ac1598e9704723f5c297868f05020a3c31f81070b5e004c6ba8331138200b424984ff05b61ad40aa84950512026a055c0910bda17bc0108ef31385004631f80190bc217bc00892e50ba2087443c940d2815004600985ed0bc202ac00080111ba502ae00985ed165d024626a859507d64cd44618a8880370994a15801b012209aa054c735062e0fda052c591098a175a035c2c900ce01aa004c0090e95027e00492d4813732240198ced1a8a117c72f83f50289024e3318e74811b0b1436386d9087a14dc9a084a301ee0e6a045cebf08ce3d7a040c6c70d9230c203cc0a902423cf203bc73321a901d6715929b1c4901ce9ac92b9171501ae052876280cf085411f938c807b082401cc317007100be18a801f007100b631b827e805726ec0c1401d865a0092004c01d10ee002200ec0750faa05f400e40099a7e002200ec95d004e002601780090056007403a8077005a00f44828f7112223ab43cc933b1e6a241a01ec02d005601d44598906805b00b4004832b003a01d4039803d1d5a064c0c788f50a36148408088f11e6e23b201ec79b0fd24f9c004402d80120cac03a807300ee0a54464825b0e2a064c3cd87e90de9003e39a84e101d500260468009116e00ac456807300ee22ac14a800f0e2a034a007c009011a22dc01588ad005a2304364800f11ae22ac14a8329003a484c316863311a227dc466402d805a136c00e402d803a002401688d70e66023445b88ab005622b414a83290eda4a344d688af1cb622d2016c009011a22dc455802b115a0a5403980770c62034a015c067005a00ac01e806b1b3627c428d808d12da007403a807900ee136c6488f3501c64e643eb843b0d4a1aac4f087cf22161b8c4c78531093240a4498406b811a11640ba402d810200b4017807500ee01ac0ae882680d701d403c8e9f003a1cd41678529132900b601e802b00ea01e403b806b10aa205404f802d0102146c74f8d3901160cac30689a88117007439a808d12c2024c4b340818056267a016c019005600f40358855102a027c42b87dd011a00b4045406b803a1cd4015807500f201dc035809f1dda183c04d89ad003202044ff84d31d3e274204fc07500f227ec28d8e9f1a7213d44e5818b13c9026e03a807900ee3bb4757860f18d627d44d68e9f0dc2179c92f89c680d7007403c807700d626bc776860f18d612ac4d6406b904e1f74046807500ee05a400e807900ee183c035403d8012019c465803d003a1cd40158009118e01d403c8e9f1a72230446280938a5207c2033c02b001201d403c8067118e333c01ec8270fba00f2033c08d00ce0c9c195893c80d7031c4d640678a3e00ac00e808d00ea01e4039806712d2333c413879d032a040497c891f064224f2033c08d00563ab40b88798805702344ae802b00ea01dc0338ead0f324cec0ad40678056007400488b5007a0c8c3ee87d511421f8c9a088c51156312404d88d68057019c31c801d001202ec046802b00e225b2015c0670c72007400480bb005601c4648402b80ce01d403b8f35005601d403b8f350faa1f8c19180670c72007400480bb00d601c639a947680d7312447a402b8fb61e6c1918639003a002405d807500e600ac03583f511963f5c47a8515032a040497c89310156351c4d6406ba8ee283a033c08d00ea01dc033806b00e2252c4b88a231e6a1f6c3cd8ead07ea282a038c06700d6023403a807700e2024c05b893c812701d40be408b80ea01dc4a68f3512e501c6033806b00f201dc3ec87db100a1e6c757860f135a007404680c712de286475683f5140901ae00e800900f201dc46888d7007a1f644028eaf0c1e23344d685ed2879019e01689ae807b)))) (q (q (ReplayFast.packedGroup 6 0x34c201cc99d001a074c01a927b007206343698e93064628446484039933a00340e980350dee22043f5829f068100be67786cd121634a2016c2df008e374a014d40d047a08d200ac2fb0029007635e82b4802b004c006c009000f001c0e98286801300cc67b829f28aa34fc44087eb012e0d02002c009018a0012004cdbf005e00340048015003a092c002802901b600b469f401d803a00bc6df8013196d00766df800d001200543878005005200e4210802f007600746228e2527e238345a3927b126a37ac71584b104f100ee0178dbf001a002400a80291a3e2fec58a80e1126a348201cc02f1b7e003400480150052001406d8bce805f00a46df800d0012005431a870f000a3bac003402d91021fac0068080805336fc014800d00120052014c0090bfe00346df80291a4a2cb462586d30de621dc43a88810faa47f43e587eb1f324a1c37a840b197a24d48f881eb21e900a6006802d26b236fc00486cd0de621dc43a88810faa47f43e587eb005217fc14e8afd1d1a0564582402d805236fc36686f311021fac9af8c8e80530034679401f824a00a200ec0131b7d00360e8800480132674002c00900e60e540398079005a0024039801f0072007400686c7253600140178b1515e22d143198914805f00bc002801f007201cc004801d253600b40068cf3000602e45df8bcd107a00fc5e4877717a900360068c44803b0014016802f008200745a38bcf1a3e04546f582950d9200ec909401d8082007c002803d009e3484032801d1715013e01e80410072007c002804f16d2311c64e801c809f00f4020801f000a013c2908519045237b2027c03d000a02e45d7403d8d8e010400f800500e600240178b1502ce2d24578803d0c661ccc2f992e1122a484c5a58b45051e10ac1c9404180f201ca01cc85900e5007e542801f05f6299200fca39000a293c14a802d15a618cc3638073001200bc94e8229242614c456a929b009e30bc0014005805a00146db400d8b7a007c2f580751a3e4f9c7618a710fc2383429891fd09964274729400580e6216400280f100721b1c0178dbd0c5e2c9477d800d007200146de80f1005e06843ef807300120e545fd8cd11a41001601c800d00e6002426e8735251a010429482cf00aa00147198c4b00d238da002c055005a1a44039800909ba1cd494687fb005e014c0b7800480ab00bc619803c80a700b434880730012137439a928d005e0a740028a9d0f862de2020c073001213743fd8039001a1b1c01780a51b7a00f43178efb19e500163fd86c703421f7c77d80051a4100f63638b2d0b922d2201cc073001217cc01e8039062e277a01ec315011d00e6039803900f214ba01cc63d10b200e2006c0730012007c370929b001a2164758863d0a5e00e61a38398801b01cc004929b01e2007c0178b2519e600fc6de4009850e36fc018802d005e01e418b80090942003425284af007a00e470689a71c4900f659e89a7168900e618b82fb007a002c0208dad0072082461c403d80620de418b813f0006389c3178054801b0c5c03c803305f600c4016802f166637ac67786c7001a1b8400584df1bde000c6cd862f083e3c2a004c31700f200cc17d8031005a00246f58cef1572003436386e10016137c6f7836d1b3500365998c2d007a37b2004cb25155200c40298317006600bc2908071001201843d28d0f01163484370800b18d2137c692800d1a39002636c852106f245049f387e30fca20ec40887cf1ebe11ac2328103020a1a9c35584410b560b9c17481f9001101c617d8c1c80c31ccc1708d2480a701e4016802f15a604540198d1f05f631145a386c9239e4f9c3f187e50fc21f543e791fd1f3232dca1893d300e238aa016c0610252018499a863f050e014c016809b1c7500b617d805300c200b40638b2d1c6600f4625405380a60bec0198061050e00bc6df8b25183a33cc063829d191e396c6dc4073850e36fa029c0a500c20a1c01787a30112014c0428df11ba61b249084053850e02240298072811318a46df8dbb0be21e82039c287157237c405485f104a633ba029c0610f46172c0528287005e1b243d3886300e617c45a68dd30c8e19d414e805280e718fc0654061850e36fc0508089072a36f4050815f014a00bc0398b8b162a33bc36483d300c23482039c0730142057c052802f175e2aa4318815f010a0324054cb3310b2376c6168ec31ed2366c94d8dec814b197c6cc40a181120a1c6de8dbf006633cc019807301120ae459280a11ed236e2050c0310bc602a42178fd922c50226143802d1b7d02065a38cb7179e13a468f4071845a189c3208601289638b2029c3131a4d00be1798053064e2c146348287197e0e0c017801f10b62fba029c2f3150a014c1438ad680a728e41c1802f003e29941048ad4807736dc3198bae806f1d2433040318062014c05980370e6a138418b87090d5e1b8401d80711ae500ee0598031006e1cd418b84e10e121b8403c8d5d00762a7c29087a51a8a481c641403b806e014c018835927c100de17d803319b6020401d8a9b065600dc36c80b700a62c740448d51053a31243e191c50fc635fc32087d5289608b4a188c90811312ac018403b816e00c40558081011200ec0508b1d010e3242050c0ad0005022601886c70d92352c0798d9a81032c7405b8031062e002c6a8829d0102) (ReplayFast.packedGroup 6 0x263c2fa8f91264e1b9c09d813901e203049bf80b480ff02c403f4103820614ac071852d0a2a012c0878105010200dc03a86c92749043e67780890d92073c086c99d00c104162968515020a042e040806b006e1b24043410581c614ac296810300d204c422881cf01f1040e02580fd864601c205dc2fb00f9009603880df01a61b1c28a803700d2009436a84ad2762020c8cd807500e6190405d87e5237e1f3c9e9813d00f903ee4ce803e81f3267403e40cb80d601c414e803680bf032c189805e819702dc06b80cb00d6419c06940cb83a22cb404e86c701a6032c90840518036014207bc00901c211ea018c3af006103d61d9803081e70ed401840f189ce1542077c4e724010016286800481d70f9c00240e982f20012073c547000903962a4800481c7149c00240e18a4a001206fc52300090376227800481b71c4400240d985963172021d3350085031e0af802a815f14741b040ab81de213204ec09d018d027e0fd8036813b02ac7d4809e805b01c4034891500cd006e019801b002600b47da823d0392027200ec01d0736009a04ed331059900b600d80130e164cc4158873b0c7a10b434c80af054d006e00d83130aaa10b4214809d04ed006e31e82b10bfe07440ed801a800f001c01640d7800e3742015c0070055035600380d68087001c02140d3800e374a067c00708090336003843280ff001c03f40cb800e0e2a064c0070ee5031e003882a818b001c31040c3800e176a05ec007061902ee00381fe8173001c14540b7800e0692059c0070c2102b6003848a8157001c86340a9800e4182052c00718b5028600391d0813f001c8a64099800e26ea04bc00713ad02560038e228123001c621408f800e32ca045c00718e902260038d2e8103001c6d2407d800e30a203ac007177501ce0038db280e3001c67f406b800e3762034c0071b91019e0038ab480c3001c6014055800e30da029c00716a1013e0038b968097001c64d4047800e2e02020c00717e500fe0038b6c8077001c62f4039800e2a4201bc007165d009e0038b42803f001c57c401d800e2c0200ac0071675004e0038dd680131124002400780260a1c00f8147000e1bbc00e8725006e155c4ce81191ce2009c39f93f1001212c401c8005008233c465693f3009d002600a8287003a1c9408c8e7118122674004803f000e22f465140398dee21fc40c8f19006f34fc1438009007e001c01b8039028e007c14380090e1e001c0e884211a624044699403791021fac00f8287028e1c3c0238421006e002401f80071c963f446634037803e051c3878287084221d48fe803f000e00dc74689350076315a01bc03f000e332c7f58036808f0a1c004803f000e00e671e8c91126a2674627401d802a001c143801f028e18e4004870f007e1b1473780910ae2000c0a78027008e012c71e8a07192234a43668053126a0c8c43b8c4f0f4e3f14164803904ba14c44bd92e90792007496f404b8096014e143801f028e024431c870f1cde002400386ef214e0d9c37b404b850e007c0a386390ae2001429a8782808f007c0a38287008e18e42b88f6d0009011e0138287003e051c04886390e1e39bc001803f000e1b1471f8c911a52037404340418c7215c4293856711ce00a64538028806f0a7404c401f802600ec0038c21002600240038dcb003e004c143803f000e429c49a88810fd61bd40e88c6c803f00245da8b710076243c01f400d819e027a004c03703a6004c003821f025a004c0a38007001a002401b82a5003e13cc0204037803e004c003800d0012051c01b81ef09e6011c89c8040808f074401b800d0026001c004927b0006007c0a381ef009500de0098007001a002404a8013000e003437780370006302c0048147050e011c5ef86550bd20a0c832937a808f009c00f8013000e13cc0c8401f804e004c003827d008e051c0098007001a00241a9814f00ca0184a028055000e302c0a7800528ea18e4004859911d6187411683d90bbe1acc37988770faa208400f8b7b0ffa14f40298c3c80ab18e438786ef0e7e39bc02a40658b320a0c10b865d11d5018637381470b32480a02ac0070dde013c4bd80370e79011ea028013001a051ca3a86390b3223ac30e823d05060f9c02385d880a733c48f88cac809f001c1314047800e002437785e9050e15c40eb873e801b0b240238013001a013c279805300aa001c4ce83d7227236ac7538dc080ab014c0098047009e13cc0068007133a49041ce8a510e924592029c1df0026013c003804709e6051c2cc86e91a7e21dc362899d07ae014c3de89e30f4d014e00383d7152a256a027c047028e0e142f48014808f051c2cc86e90e1e1b0c31c80470576014c748865b047a51d4027830903ba030a029c1470b321ba438786c300ce255a027c1470c7200342cc86e90e1e1b0c21d8d3f0026014c001804f008f1664374870f0d86115ca3a8067008e0bfa027c87523fa21dc4108007000a25ec27883d9009e3a42029d4750b321ba4387806b0d85013e32089c8808f4ba4143400d80260032020c00714a23c8a01fc013000e2ca201ec63904ca01f41344007800e00ee4ce8286807334fc44087eb26be44b43cb40358a160012017c1d30005003614381d324f607444ce800d099a00e4006803519de1b346948bfd005e2c5c41980050a62113c6368f91126a)) (q (ReplayFast.packedGroup 6 0x2c645a99171165a18bc0558323160d00460018005001a003c5a7800b1b5a01e42719217166d00360018a1700170044272800300160014217816100190046272916b0006001c10e800109ca05847cd8033001e0014079803101ea45c48b791751cc6018c267800300f20112007c00f09ca001c2de821d000247940b08f9b0b7a45ac8ba80f5029245ba007c003000e16f410e8001001e49c43bb801124fe3cbc8f240118006003c93883310b7a003c0088007043a4794000401180063c7c38e8777099649c43718483000e087400080591db2199c05380bf0cc610548b7917122da45cc8a38f89092a15740688271029a037405180ef2189003e00185bd000e003c00a87fb0e1a00443338663082e046a008c015001e000c3fd80070b7a0874000800523ca06fc0498010801f000c2de801309c6000c00380050ff61c34333800f014e198c20b91731e2e45c200ac4e30005004e00180070b7a087400091e509c6000c3fd88828023000402e917f090e4262003c007000a4fac4c2400f9b5a30ec70c8109167d00367cd916f01ea45aa004c331000f0bf40014005801e000e001802b000a012c0068003004600240394005800e1ce40018529000a0bec19881811fae004404e80b30152003406b86c71099001e0e980068023000c1a293f4801312b40344007801a001406280b7013a001c06b86c70006008c8118095011e021c01340078096000c0048005018a02dc06b86c7013a04844c78ef101ee001c25084d9010e02f406a400d800a01c2003c003004600740294005a482000e001936d00fa005401b808100961b6400380190022004c05680d702661f3416282e5040e0014228930105ce03b41748899250e06b47cc86490c961e2c412802d0b1a01d409987b3052e07ec3a0822b1e4e0dec0064015802a034c1138002802b001c323804b000e006400886d5002a042401f8055064a1b241f04015809600640088005003e0054192806c80330274009c1d10005004601b800326da01f40018019000e036400886410c8a004c2cc80650bbe1ad462e4011800607440088005013a019ca27804a8033000c028807c80231b24040400780d600140088021004a0b740808007002a014c31280af004d001e001803300364db428982d5152e035c1618025276e006400280d3000e0154048803f019a0c12012c003006613347818c5d0286005a010c1df000500662f485d480230c4c001c0710096004404e80028023012c038802f0007000c002810a8007012c001899d002200842288005013a03143d387e30032466c01c40198022008422880190006001427e842680070044010801900061144002807d013a015c04180388007004400c802108a2001401280030112018407e81ce8007000c0028082804b0cc40c084208033004401084510031008631e809e80330064001800501fa2134038401981b61ce406f8fd6802302040088037000a006404e80c30d921c6c3ee87a70f9a009417d80608033027406186c90f4e1f8c00c919b008d006604e91328023004431d8043004201bc54b8924802311440028011016600dc00c87a70e361f343f187dd004a1bd403a40258166022c02793d302e650c40698fe90025004600886c908a2025c02a863b00de0b2449240118166004400cc005020600dc0018019079e01d4038804b01ae016c0094011802226740204011800a1e9c3f180fb006e13a40864005800a028405480b90ba60bec019807d00e203fc02540058c4e00ec00280c9002238d4098804d090100160258029030e00ec03f86270e2e00d4040807b01ae006c06d8037007a01a41a0883d0fc61f943f080730faa1f3c8fe80dd0092034c01293d30daa4af403e872f0c821bac1648531237e0b6c0fb8004809316645ef8c6f045a50c403e403d81be0f3a01ac03b003601c2014c02901f2019a014c03b00fe036c38a86270e2e026404080670136038c775835101ae01a4046807301ba00d407380e5005100d60718035000a03ac07480288077017c3138717019e02dc05280b500e2012c17d833100761b642c98b2d009200f409a8107045a50c43ae87d70f9e02c487a407f80fe006c05ac12b016d01fe0258081087e02ec03f80b7014a03fc03840b1844208947c3407f85be0cc4313807f0192027e021809a80ff1b6416287130c4e1c5c03f92870e5a14f4320809f045a50c43eb87cf105a0b942c382050b7e034c8208072813f1b643968641250e14f429882c511d61a8c35e86b109da1f341738ea300e501fe36c82c51132226c3ea87b10f9e50c4172822d17be034c2c485c101ae00448d7407b80221e8202fc07f00f618bc06b866b08ba017a03fc66b017101ee33580b90c5e035c31480130b2619ac01e822d009601c4065875d017501461898006805b16a404f8074804701e401180d700f600cc363927b154a00b40118079016e01440544023824201ec03c80330086008a03dc0c70242111c25f807b264e263c458807f0bd202d203dc079097e4a1403d80b12482030a058c079097e4a1404e80d701a6162403d80a91326111c1ba93fe80ff048405884bf00f2111c9d3809d1dea0dd477b807b0172263c92080c30182080c03f80b48183035c37880d2816b12fc77787211dea0e244c784470b364c9a058c4bf1dde03843908079088e3bd41c48ef7264a) (q (ReplayFast.packedGroup 2 0x36b4008800b000e0014009807909c645c49f484a3228e33bc14e8e028027000c1ca800a800b000c006800f0022001c0058395000a390c695829d27d2451a000c011000e003410e80010016000c3bb84cb24e24fa4031814b02ae005c93e401180060034788800b001e001457f8b4f002249c404284cb0eee) (ReplayFast.packedGroup 0 0x183171cca0024001800b00ee000c006800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34340 : (runProg 6 (evenMask 217) (s34340,get4 s34340 0) p34340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R Z6922 u28 28),(R u1 Z3 1)⟩,⟨(R Z888 u26 26),Z4643,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1990 7),Z5439,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2723,Z5777,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R Z7154 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z4981,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u122 122),(R Z5526 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2913,(R Z6064 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z440,(R Z4183 u84 84),(R (R Z7535 u31 31) u82 82),Z440⟩,⟨Z1391,(R Z5100 u84 84),Z1391,Z1391⟩,⟨Z2330,Z5608,Z2330,Z2330⟩,⟨Z3115,Z6504,Z3115,Z3115⟩⟩,⟨⟨(R Z649 u93 93),Z4482,(R (R Z7746 u28 28) u52 52),(R Z649 u93 93)⟩,⟨Z1740,(R Z5233 u93 93),Z1740,Z1740⟩,⟨(R u80 Z2499 80),Z5690,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3412,Z6774,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z6982 u28 28),(R u65 Z26 65)⟩,⟨Z971,Z4702,Z971,Z971⟩,⟨Z2048,(R (R Z5458 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2769,Z5812,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R (R Z7258 u31 31) u99 99),(R u7 Z315 7)⟩,⟨Z1203,Z4999,Z1203,Z1203⟩,⟨Z2242,(R Z5544 u93 93),Z2242,Z2242⟩,⟨(R u57 Z2937 57),Z6216,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4321,(R Z7594 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5136 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 Z2367 62),Z5627,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3198 126),(R Z6572 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4524 u38 38) u102 102),(R Z7771 u31 31),(R u80 Z691 80)⟩,⟨Z1788,Z5251,Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R (R Z5713 u38 38) u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3489,(R Z6843 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7018 u99 99),(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),Z4922,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z5477,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2825,Z5841,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4083,Z7342,(R u71 Z332 71)⟩,⟨(R Z1234 u84 84),Z5017,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2271,(R Z5566 u93 93),Z2271,Z2271⟩,⟨(R u121 Z2963 121),(R Z6352 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7644 u28 28),Z545⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5160 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2417 63),Z5650,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4558,(R Z7799 u99 99),(R u71 Z749 71)⟩,⟨Z1856,Z5270,Z1856,Z1856⟩,⟨Z2629,(R (R Z5732 u38 38) u102 102),Z2629,Z2629⟩,⟨Z3531,(R Z6865 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R Z7118 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R Z4955 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2151,(R Z5509 u93 93),Z2151,Z2151⟩,⟨(R Z2873 u127 127),Z5980,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4124 u84 84),(R (R Z7491 u28 28) u82 82),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1355,Z5045,Z1355,Z1355⟩,⟨(R u76 Z2287 76),Z5590,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3046 121),Z6436,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4431,Z7723,(R u80 (R u76 Z589 76) 80)⟩,⟨(R u1 Z1668 1),(R Z5208 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5669,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3352,Z6743,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z804 80),Z4595,Z7845,(R u80 Z804 80)⟩,⟨Z1897,Z5307,Z1897,Z1897⟩,⟨Z2693,Z5756,Z2693,Z2693⟩,⟨Z3614,Z6889,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z6929,(R u1 Z7 1)⟩,⟨Z926,Z4654,Z926,Z926⟩,⟨(R u7 Z1996 7),Z5445,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2741 u61 61),Z5784,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,Z7167,(R Z272 u38 38)⟩,⟨(R u71 Z1172 71),Z4985,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z5530 u93 93),Z2198,Z2198⟩,⟨Z2920,Z6084,Z2920,Z2920⟩⟩,⟨⟨(R Z462 u12 12),Z4203,(R Z7557 u82 82),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5111 u84 84) u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2339,Z5612,Z2339,Z2339⟩,⟨(R Z3120 u122 122),Z6517,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z657,Z4494,(R (R Z7751 u28 28) u99 99),Z657⟩,⟨Z1753,Z5238,Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z5695,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3424,(R (R Z6799 u82 82) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R (R Z6992 u28 28) u31 31),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4723,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2062,(R (R Z5462 u38 38) u102 102),Z2062,Z2062⟩,⟨(R u62 Z2774 62),Z5821,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4050 u84 84),(R Z7274 u99 99),(R u71 Z319 71)⟩,⟨Z1208,(R (R Z5004 u38 38) u102 102),Z1208,Z1208⟩,⟨Z2247,(R Z5551 u93 93),Z2247,Z2247⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4330,(R (R Z7603 u31 31) u52 52),(R u90 Z486 90)⟩,⟨(R u62 Z1515 62),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z5632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6588 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z705,(R (R Z4531 u38 38) u102 102),(R (R Z7777 u31 31) u99 99),Z705⟩,⟨Z1818,Z5256,Z1818,Z1818⟩,⟨(R Z2582 u52 52),(R (R Z5718 u38 38) u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3500,(R Z6847 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R Z7032 u52 52),(R u65 Z63 65)⟩,⟨(R Z1075 u93 93),(R (R Z4926 u38 38) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2115 121),Z5484,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2833 63),Z5850,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4094,(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5022,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2275 76),(R Z5573 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6368 u31 31) u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4391 u93 93),(R Z7689 u28 28),(R u76 Z576 76)⟩,⟨Z1637,(R Z5167 u84 84),Z1637,Z1637⟩,⟨Z2440,(R (R Z5656 u38 38) u102 102),Z2440,Z2440⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4570,Z7812,(R u80 (R u76 Z790 76) 80)⟩,⟨Z1861,Z5277,Z1861,Z1861⟩,⟨(R Z2635 u52 52),(R (R Z5736 u38 38) u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3551,Z6874,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R (R Z7130 u28 28) u99 99),(R Z163 u12 12)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4967 u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2161,(R Z5513 u93 93),Z2161,Z2161⟩,⟨(R Z2877 u127 127),(R Z5996 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7508 u82 82),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5060 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2299,Z5594,Z2299,Z2299⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4439,(R (R Z7733 u28 28) u31 31),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),Z5214,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z5676,Z2482,Z2482⟩,⟨Z3359,Z6747,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),Z4610,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R Z5419 u93 93),Z1914,Z1914⟩,⟨Z2698,Z5761,Z2698,Z2698⟩,⟨Z3618,Z6893,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z6955 u82 82),(R u1 Z16 1)⟩,⟨Z942,Z4666,Z942,Z942⟩,⟨(R u71 Z2013 71),Z5449,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2746,Z5794,Z2746,Z2746⟩⟩,⟨⟨(R Z295 u102 102),Z3878,Z7216,(R Z295 u102 102)⟩,⟨Z1187,Z4989,Z1187,Z1187⟩,⟨Z2210,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2210,Z2210⟩,⟨Z2924,(R Z6136 u31 31),Z2924,Z2924⟩⟩,⟨⟨(R u90 Z472 90),Z4227,(R Z7581 u99 99),(R u90 Z472 90)⟩,⟨(R u76 Z1430 76),(R Z5117 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2346,Z5618,Z2346,Z2346⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6533 u28 28) u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z675 u16 16),Z4506,(R Z7760 u28 28),(R Z675 u16 16)⟩,⟨(R Z1760 u102 102),Z5242,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2535 121),Z5702,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3441,Z6813,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7001 u31 31),Z35⟩,⟨Z1032,(R Z4908 u84 84),Z1032,Z1032⟩,⟨(R Z2078 u102 102),Z5467,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2787 62),Z5828,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R Z7322 u28 28),(R u71 Z324 71)⟩,⟨Z1223,(R (R Z5008 u38 38) u102 102),Z1223,Z1223⟩,⟨Z2254,(R Z5556 u93 93),Z2254,Z2254⟩,⟨(R u121 Z2955 121),Z6264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4343,(R Z7615 u99 99),(R Z515 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5148 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2401,Z5638,Z2401,Z2401⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6600 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4540 u38 38) u102 102),(R Z7783 u31 31),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1823,(R (R Z5261 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2598,(R (R Z5722 u38 38) u102 102),Z2598,Z2598⟩,⟨Z3506,(R Z6853 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7045,(R u65 Z70 65)⟩,⟨Z1080,Z4931,Z1080,Z1080⟩,⟨(R u121 Z2123 121),Z5489,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2839 63),Z5863,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4107,(R Z7364 u31 31),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5029,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R Z5578 u93 93),Z2279,Z2279⟩,⟨(R u57 Z3021 57),Z6408,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4415 u93 93),(R Z7694 u28 28),(R u76 Z580 76)⟩,⟨(R u80 Z1649 80),(R Z5176 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2451 u127 127),(R (R Z5660 u38 38) u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3326,Z6726,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4579,(R Z7824 u99 99),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1867 u99 99),Z5287,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2646,(R (R Z5741 u38 38) u102 102),Z2646,Z2646⟩,⟨Z3579,Z6878,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3840,(R Z7137 u31 31),Z194⟩,⟨(R u7 Z1135 7),(R Z4971 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z5517 u93 93),Z2173,Z2173⟩,⟨Z2894,Z6020,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z405 1),(R Z4159 u84 84),(R Z7518 u82 82),(R u1 Z405 1)⟩,⟨Z1372,(R Z5065 u84 84),Z1372,Z1372⟩,⟨(R Z2316 u61 61),(R (R Z5599 u38 38) u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6476,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z609,Z4455,(R (R Z7737 u28 28) u31 31),Z609⟩,⟨(R u65 Z1704 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z5681,Z2488,Z2488⟩,⟨Z3376,Z6756,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z853 65),Z4623,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u102 102),(R Z5425 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2706,Z5766,Z2706,Z2706⟩,⟨Z3641,Z6897,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z6972 u28 28),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4683,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u99 99),(R (R Z5454 u38 38) u102 102),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2761,Z5799,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R (R Z7250 u28 28) u99 99),(R u7 Z304 7)⟩,⟨Z1197,Z4994,Z1197,Z1197⟩,⟨Z2238,(R (R (R Z5539 u38 38) u93 93) u102 102),Z2238,Z2238⟩,⟨Z2928,Z6192,Z2928,Z2928⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4247,(R (R Z7590 u28 28) u99 99),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u76 Z1439 76),(R Z5122 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z5622,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3193 62),(R Z6552 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4518 u38 38) u102 102),(R Z7765 u28 28),(R u80 Z680 80)⟩,⟨(R Z1764 u102 102),(R (R Z5247 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2544 121),(R (R Z5709 u38 38) u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3451,Z6835,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7005 u31 31),(R u1 Z39 1)⟩,⟨Z1047,(R Z4913 u84 84),Z1047,Z1047⟩,⟨(R Z2082 u102 102),Z5473,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z2807 126),Z5833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4074,Z7338,(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),Z5013,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2266 u12 12),(R Z5561 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2959 121),Z6281,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4359,(R Z7628 u52 52),(R u76 Z523 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5153 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2408,Z5644,Z2408,Z2408⟩,⟨(R u126 Z3304 126),(R Z6652 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4547 u38 38) u102 102),(R Z7791 u31 31),(R u71 Z742 71)⟩,⟨Z1831,(R (R Z5265 u38 38) u102 102),Z1831,Z1831⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5727 u38 38) u102 102),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3519,Z6859,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R Z7097 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,Z4935,Z1098,Z1098⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨Z2855,(R Z5918 u31 31),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R Z7379 u99 99),(R u71 Z364 71)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5038,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u76 Z2283 76),(R Z5584 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6420,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4423,(R Z7713 u99 99),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1654 u94 94),(R Z5185 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2455,Z5665,Z2455,Z2455⟩,⟨Z3337,Z6737,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z800 80),Z4590,(R (R Z7830 u52 52) u99 99),(R u80 Z800 80)⟩,⟨Z1871,Z5295,Z1871,Z1871⟩,⟨(R Z2662 u99 99),(R (R Z5750 u38 38) u102 102),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3594,Z6884,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7148,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4976 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),(R Z5522 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2905,Z6052,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u84 84),(R (R Z7526 u28 28) u82 82),(R u65 Z428 65)⟩,⟨Z1384,(R Z5071 u84 84),Z1384,Z1384⟩,⟨(R Z2321 u61 61),(R (R Z5603 u38 38) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3102,(R Z6493 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z629,(R (R Z4471 u38 38) u102 102),(R (R Z7741 u28 28) u99 99),Z629⟩,⟨Z1726,(R Z5229 u93 93),Z1726,Z1726⟩,⟨(R u80 Z2493 80),Z5685,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3385,Z6760,Z3385,Z3385⟩⟩,⟨⟨Z868,Z4632,Z868,Z868⟩,⟨(R u7 Z1981 7),Z5434,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2716 u84 84),Z5771,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3647,(R Z6907 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z6923 u31 31),(R u1 Z4 1)⟩,⟨(R Z889 u26 26),Z4650,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2726,Z5780,Z2726,Z2726⟩⟩,⟨⟨Z268,Z3866,(R Z7155 u99 99),Z268⟩,⟨(R u71 Z1167 71),Z4982,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z5527 u93 93),Z2189,Z2189⟩,⟨Z2914,(R Z6068 u31 31),Z2914,Z2914⟩⟩,⟨⟨Z447,(R Z4184 u84 84),(R (R (R Z7537 u31 31) u52 52) u82 82),Z447⟩,⟨Z1392,(R (R Z5103 u84 84) u93 93),Z1392,Z1392⟩,⟨Z2332,Z5609,Z2332,Z2332⟩,⟨Z3117,(R Z6508 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R Z650 u93 93),Z4486,(R Z7747 u28 28),(R Z650 u93 93)⟩,⟨Z1741,Z5235,Z1741,Z1741⟩,⟨(R u80 Z2500 80),Z5691,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3413,Z6775,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z6983 u31 31),(R u65 Z27 65)⟩,⟨Z973,Z4711,Z973,Z973⟩,⟨(R Z2052 u38 38),(R (R Z5459 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2770,Z5814,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),(R Z7261 u31 31),(R u7 Z316 7)⟩,⟨Z1205,Z5000,Z1205,Z1205⟩,⟨Z2243,(R Z5545 u93 93),Z2243,Z2243⟩,⟨(R u57 Z2939 57),Z6224,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4322,(R (R Z7595 u28 28) u52 52),(R u90 Z483 90)⟩,⟨(R u62 Z1504 62),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),Z5628,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3201 126),(R (R Z6576 u31 31) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4526 u38 38) u102 102),(R Z7772 u31 31),(R u80 Z693 80)⟩,⟨Z1789,Z5252,Z1789,Z1789⟩,⟨Z2560,(R (R Z5714 u38 38) u102 102),Z2560,Z2560⟩,⟨Z3491,(R Z6844 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R Z7025 u52 52),(R u1 Z44 1)⟩,⟨Z1072,(R Z4923 u93 93),Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2826,Z5844,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),Z4086,Z7350,(R u71 Z333 71)⟩,⟨Z1235,Z5018,Z1235,Z1235⟩,⟨(R u76 Z2272 76),(R Z5568 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6357 u82 82),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z4380 u38 38) u93 93) u102 102),(R (R Z7645 u28 28) u99 99),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z5163 u84 84),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨Z2423,(R (R Z5653 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3318,Z6680,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4560,(R Z7800 u99 99),(R u71 Z751 71)⟩,⟨Z1857,Z5273,Z1857,Z1857⟩,⟨Z2630,(R (R Z5733 u38 38) u102 102),Z2630,Z2630⟩,⟨Z3545,(R Z6866 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7120,Z141⟩,⟨(R (R Z1123 u82 82) u94 94),Z4956,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2154,(R (R (R Z5510 u38 38) u93 93) u102 102),Z2154,Z2154⟩,⟨Z2874,Z5984,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4135 u84 84) u93 93),(R (R Z7494 u82 82) u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,Z5052,Z1361,Z1361⟩,⟨(R u76 Z2288 76),Z5591,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z3047 121),Z6440,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4432,(R Z7725 u52 52),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u1 Z1672 1),Z5209,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5670,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3353,Z6744,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z808 80),Z4602,(R Z7849 u52 52),(R u80 Z808 80)⟩,⟨Z1908,Z5308,Z1908,Z1908⟩,⟨Z2694,Z5757,Z2694,Z2694⟩,⟨Z3615,Z6890,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z6930 u52 52),(R u1 Z12 1)⟩,⟨Z932,Z4659,Z932,Z932⟩,⟨(R u7 Z1997 7),Z5446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2743 u61 61),Z5786,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z287,Z3875,(R Z7168 u52 52),Z287⟩,⟨(R u71 Z1174 71),Z4986,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2202,Z2202⟩,⟨Z2921,Z6092,Z2921,Z2921⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4206,(R Z7561 u82 82),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R (R Z5113 u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,Z5614,Z2342,Z2342⟩,⟨(R Z3121 u122 122),Z6520,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z658,Z4498,(R (R (R Z7752 u28 28) u52 52) u99 99),Z658⟩,⟨Z1754,Z5239,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z5696,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3425,(R Z6801 u82 82),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R (R Z6994 u28 28) u99 99),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4724,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2073,Z5464,Z2073,Z2073⟩,⟨(R u62 Z2777 62),Z5823,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4051 u84 84),(R (R Z7276 u52 52) u99 99),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5005 u38 38) u102 102),Z1210,Z1210⟩,⟨Z2248,(R Z5552 u93 93),Z2248,Z2248⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4334,Z7608,Z493⟩,⟨(R u62 Z1516 62),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),Z5633,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6592 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4532 u38 38) u102 102),(R (R Z7778 u31 31) u99 99),(R u7 Z716 7)⟩,⟨Z1819,(R (R Z5258 u38 38) u102 102),Z1819,Z1819⟩,⟨(R Z2584 u52 52),(R (R Z5719 u38 38) u102 102),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3501,(R (R Z6849 u31 31) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,Z7033,(R u65 Z65 65)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z5485,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2834 63),Z5854,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4095,(R Z7357 u28 28),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5024,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2276,(R Z5574 u93 93),Z2276,Z2276⟩,⟨Z3018,(R Z6380 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4407 u93 93),(R (R Z7690 u28 28) u99 99),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5168 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2448 u127 127),(R (R Z5657 u38 38) u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3323,Z6713,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4575,(R Z7813 u52 52),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1863,Z5278,Z1863,Z1863⟩,⟨(R Z2637 u52 52),(R (R Z5738 u38 38) u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3572,Z6875,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3833,(R Z7132 u28 28),Z164⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z4968 u38 38) u93 93) u102 102),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2162,(R Z5514 u93 93),Z2162,Z2162⟩,⟨Z2878,(R Z6004 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u84 84),(R (R Z7512 u28 28) u82 82),(R u1 Z392 1)⟩,⟨(R Z1367 u31 31),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2302,Z5595,Z2302,Z2302⟩,⟨(R u121 Z3060 121),(R Z6460 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,Z4442,(R (R (R Z7734 u28 28) u31 31) u99 99),Z599⟩,⟨(R u65 Z1694 65),Z5216,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2484 80),Z5677,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3372,Z6748,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),Z4611,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1918 u102 102),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z5762,Z2700,Z2700⟩,⟨Z3619,(R Z6894 u99 99),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z6961 u28 28),(R u1 Z17 1)⟩,⟨Z943,Z4667,Z943,Z943⟩,⟨(R u71 Z2018 71),Z5450,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2748,Z5796,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u102 102),Z3879,(R Z7217 u28 28),(R Z296 u102 102)⟩,⟨Z1191,(R (R Z4991 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2213,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2213,Z2213⟩,⟨Z2925,Z6172,Z2925,Z2925⟩⟩,⟨⟨Z473,Z4236,Z7584,Z473⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5118 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2347,Z5619,Z2347,Z2347⟩,⟨(R u62 Z3188 62),(R (R Z6536 u28 28) u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4514 u38 38) u102 102),(R (R Z7761 u28 28) u52 52),(R Z676 u16 16)⟩,⟨(R Z1761 u102 102),Z5243,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2538 121),Z5703,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3443,Z6814,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z7002 u31 31) u99 99),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z4910 u38 38) u84 84) u102 102),Z1038,Z1038⟩,⟨(R Z2079 u102 102),Z5468,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 Z2790 62),Z5829,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4066 u93 93),Z7332,(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5009 u38 38) u102 102),Z1224,Z1224⟩,⟨Z2256,(R Z5557 u93 93),Z2256,Z2256⟩,⟨(R u121 Z2956 121),(R Z6268 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4348,(R (R Z7616 u52 52) u99 99),(R Z517 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5149 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2402,Z5640,Z2402,Z2402⟩,⟨(R u126 Z3301 126),(R Z6632 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4542 u38 38) u102 102),(R Z7787 u31 31),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1825,(R (R Z5262 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2607 u122 122),(R (R Z5723 u38 38) u102 102),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3509,(R (R Z6854 u31 31) u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3806,(R (R Z7086 u31 31) u82 82),Z88⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5491,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2848,Z5864,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4108,(R Z7365 u31 31),(R u71 Z361 71)⟩,⟨(R u90 Z1317 90),Z5030,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2280,(R Z5579 u93 93),Z2280,Z2280⟩,⟨(R u57 Z3022 57),(R Z6409 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4416 u93 93),(R Z7701 u31 31),(R u76 Z581 76)⟩,⟨Z1650,(R Z5178 u84 84),Z1650,Z1650⟩,⟨(R Z2452 u127 127),(R (R Z5661 u38 38) u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3327,Z6727,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4582,(R (R Z7825 u52 52) u99 99),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1868 u99 99),Z5288,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2648,(R (R Z5745 u38 38) u102 102),Z2648,Z2648⟩,⟨Z3589,(R Z6879 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R Z7141 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4973 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,(R Z5518 u93 93),Z2175,Z2175⟩,⟨(R (R Z2899 u52 52) u64 64),Z6032,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4162 u84 84),(R (R (R Z7522 u28 28) u31 31) u82 82),(R u65 Z418 65)⟩,⟨Z1373,(R Z5066 u84 84),Z1373,Z1373⟩,⟨(R Z2318 u61 61),(R (R Z5600 u38 38) u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6484,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4459,(R (R Z7738 u28 28) u31 31),Z615⟩,⟨(R Z1706 u99 99),(R Z5225 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u80 Z2489 80),Z5682,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3380,(R Z6757 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u102 102),(R Z5429 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2709,Z5768,Z2709,Z2709⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z6973 u31 31),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4687,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,(R (R Z5455 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2764,Z5800,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),Z3883,(R Z7252 u28 28),(R u7 Z306 7)⟩,⟨Z1199,Z4995,Z1199,Z1199⟩,⟨(R Z2239 u99 99),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2929,(R Z6196 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u76 Z479 76),Z4248,(R Z7591 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5125 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2358 62),Z5623,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6560 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4519 u38 38) u102 102),(R (R Z7766 u28 28) u52 52),(R u80 Z682 80)⟩,⟨Z1773,Z5248,Z1773,Z1773⟩,⟨(R u121 Z2547 121),(R (R Z5710 u38 38) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3456,(R (R Z6839 u28 28) u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7006 u31 31),(R u1 Z40 1)⟩,⟨Z1049,(R Z4914 u84 84),Z1049,Z1049⟩,⟨Z2083,Z5474,Z2083,Z2083⟩,⟨(R u126 Z2809 126),Z5835,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4078 u38 38) u102 102),Z7339,(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),Z5014,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2267 u12 12),(R Z5562 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2960 121),Z6284,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4362,(R Z7634 u31 31),(R u76 Z526 76)⟩,⟨Z1606,(R Z5155 u84 84),Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z5645,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R u126 Z3305 126),Z6656,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4548 u38 38) u102 102),(R (R Z7792 u31 31) u52 52),(R u71 Z745 71)⟩,⟨Z1833,(R (R Z5266 u38 38) u102 102),Z1833,Z1833⟩,⟨(R (R Z2612 u82 82) u122 122),(R (R Z5728 u38 38) u102 102),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3521,Z6860,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,Z7099,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,(R Z4952 u93 93),Z1100,Z1100⟩,⟨Z2141,Z5501,Z2141,Z2141⟩,⟨Z2863,Z5960,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4115,Z7383,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5040,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),(R (R Z5587 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u57 Z3032 57),(R Z6424 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4426 u38 38) u102 102),(R Z7714 u99 99),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1659,(R Z5187 u84 84),Z1659,Z1659⟩,⟨Z2456,Z5666,Z2456,Z2456⟩,⟨Z3339,(R Z6738 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4591,Z7837,(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1893 u38 38),Z5296,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2663 u99 99),Z5753,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3595,Z6885,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z7149,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4977 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u122 122),(R Z5523 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2909,Z6056,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),(R Z4176 u84 84),(R (R Z7528 u28 28) u82 82),(R u65 Z430 65)⟩,⟨Z1385,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1385,Z1385⟩,⟨Z2323,(R (R Z5604 u38 38) u102 102),Z2323,Z2323⟩,⟨Z3104,(R Z6496 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z632,Z4474,(R Z7743 u28 28),Z632⟩,⟨Z1732,(R Z5230 u93 93),Z1732,Z1732⟩,⟨(R u80 Z2495 80),Z5687,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3386,Z6761,Z3386,Z3386⟩⟩,⟨⟨Z877,Z4635,Z877,Z877⟩,⟨(R u7 Z1984 7),Z5435,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2717 u84 84),Z5772,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3649,(R Z6908 u31 31),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z6925 u99 99),(R u1 Z5 1)⟩,⟨Z917,Z4651,Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2735,Z5781,Z2735,Z2735⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R (R Z7156 u52 52) u99 99),(R Z269 u38 38)⟩,⟨(R u71 Z1169 71),Z4983,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z5528 u93 93),Z2194,Z2194⟩,⟨Z2916,(R Z6076 u99 99),Z2916,Z2916⟩⟩,⟨⟨Z458,Z4195,(R (R Z7547 u82 82) u99 99),Z458⟩,⟨Z1393,(R (R Z5107 u84 84) u93 93),Z1393,Z1393⟩,⟨Z2334,Z5610,Z2334,Z2334⟩,⟨(R Z3118 u122 122),Z6512,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z651 u93 93),Z4490,(R (R Z7749 u28 28) u99 99),(R Z651 u93 93)⟩,⟨Z1746,(R (R Z5236 u38 38) u102 102),Z1746,Z1746⟩,⟨Z2501,Z5693,Z2501,Z2501⟩,⟨Z3415,(R (R Z6796 u28 28) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z6988,(R u65 Z28 65)⟩,⟨Z976,Z4716,Z976,Z976⟩,⟨(R Z2053 u38 38),(R (R Z5460 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2771,Z5817,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z317 7),Z3927,(R Z7262 u31 31),(R u7 Z317 7)⟩,⟨Z1206,(R (R Z5002 u38 38) u102 102),Z1206,Z1206⟩,⟨Z2244,(R Z5548 u93 93),Z2244,Z2244⟩,⟨(R u57 Z2940 57),(R Z6228 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R (R Z4326 u38 38) u102 102),(R Z7596 u28 28),Z484⟩,⟨(R u62 Z1509 62),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2380 126),Z5629,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3202 126),(R Z6580 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z696,(R (R Z4527 u38 38) u102 102),(R Z7773 u31 31),Z696⟩,⟨Z1790,Z5254,Z1790,Z1790⟩,⟨Z2566,(R (R Z5715 u38 38) u102 102),Z2566,Z2566⟩,⟨Z3495,(R Z6845 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7026,(R u1 Z45 1)⟩,⟨(R Z1073 u93 93),Z4924,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2105,Z5482,Z2105,Z2105⟩,⟨(R u63 Z2827 63),Z5845,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z334,Z4087,(R (R Z7353 u28 28) u31 31),Z334⟩,⟨(R u57 Z1248 57),Z5019,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2273,(R Z5570 u93 93),Z2273,Z2273⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6360 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4382 u93 93),(R Z7656 u31 31),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5165 u84 84),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2428,(R (R Z5654 u38 38) u102 102),Z2428,Z2428⟩,⟨Z3319,(R Z6684 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4562,(R (R Z7801 u52 52) u99 99),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1858,Z5274,Z1858,Z1858⟩,⟨Z2632,(R (R Z5734 u38 38) u102 102),Z2632,Z2632⟩,⟨Z3547,(R (R Z6867 u52 52) u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3828,(R Z7121 u99 99),Z160⟩,⟨(R (R Z1124 u82 82) u94 94),Z4958,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2157,(R Z5511 u93 93),Z2157,Z2157⟩,⟨(R Z2875 u127 127),Z5988,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4142 u84 84),(R Z7497 u82 82),(R u71 Z370 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5054,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2289,Z5592,Z2289,Z2289⟩,⟨(R u121 Z3048 121),(R Z6444 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4434,Z7727,(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1677 1),Z5210,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5673,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3355,Z6745,Z3355,Z3355⟩⟩,⟨⟨Z811,Z4607,Z7850,Z811⟩,⟨Z1909,Z5310,Z1909,Z1909⟩,⟨Z2695,Z5758,Z2695,Z2695⟩,⟨Z3616,(R Z6891 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3706,Z6931,(R u1 Z13 1)⟩,⟨Z938,Z4662,Z938,Z938⟩,⟨(R u71 Z2007 71),Z5447,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2744 u61 61),Z5790,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z290,Z3876,(R Z7178 u28 28),Z290⟩,⟨(R u71 Z1175 71),Z4987,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R (R (R Z5533 u38 38) u93 93) u102 102),Z2207,Z2207⟩,⟨Z2922,Z6124,Z2922,Z2922⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4211 u38 38) u102 102),(R Z7568 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1426 76),(R Z5115 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z5615,Z2344,Z2344⟩,⟨(R Z3123 u122 122),Z6524,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z669,Z4500,(R (R Z7753 u28 28) u99 99),Z669⟩,⟨Z1758,Z5240,Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z5698,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3427,(R Z6808 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z6995 u28 28),(R u65 Z33 65)⟩,⟨Z1023,(R Z4904 u84 84),Z1023,Z1023⟩,⟨Z2075,Z5465,Z2075,Z2075⟩,⟨(R u62 Z2781 62),Z5824,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4055,Z7283,(R u71 Z321 71)⟩,⟨Z1212,(R (R Z5006 u38 38) u102 102),Z1212,Z1212⟩,⟨Z2250,(R Z5553 u93 93),Z2250,Z2250⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6256 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z509,Z4339,(R Z7613 u99 99),Z509⟩,⟨(R u62 Z1520 62),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z5634,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6593 u31 31) u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4535 u38 38) u102 102),(R (R Z7779 u31 31) u99 99),(R u7 Z720 7)⟩,⟨Z1820,(R (R Z5259 u38 38) u102 102),Z1820,Z1820⟩,⟨(R Z2586 u52 52),(R (R Z5720 u38 38) u102 102),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3503,(R Z6851 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R Z7036 u52 52),(R u65 Z66 65)⟩,⟨Z1077,Z4928,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5486,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2836 63),Z5855,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4099,(R Z7359 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5026,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2277 76),(R Z5575 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6392 u82 82),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4411 u93 93),(R Z7692 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5170 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2449,(R (R Z5658 u38 38) u102 102),Z2449,Z2449⟩,⟨Z3324,(R Z6721 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z794 80),Z4576,(R Z7815 u52 52),(R u80 Z794 80)⟩,⟨(R Z1865 u99 99),Z5285,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2643,(R (R Z5739 u38 38) u102 102),Z2643,Z2643⟩,⟨Z3574,(R Z6876 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3835,(R Z7133 u28 28),(R Z166 u12 12)⟩,⟨Z1129,(R Z4969 u93 93),Z1129,Z1129⟩,⟨Z2164,(R Z5515 u93 93),Z2164,Z2164⟩,⟨Z2881,Z6012,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z398 1),(R Z4151 u84 84),(R (R Z7513 u31 31) u82 82),(R u1 Z398 1)⟩,⟨Z1368,(R Z5063 u84 84),Z1368,Z1368⟩,⟨Z2308,Z5596,Z2308,Z2308⟩,⟨(R Z3069 u127 127),(R Z6468 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z605,Z4443,(R (R Z7735 u28 28) u31 31),Z605⟩,⟨(R u65 Z1695 65),Z5220,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z5678,Z2485,Z2485⟩,⟨Z3373,Z6751,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u102 102),(R Z5421 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2703,Z5763,Z2703,Z2703⟩,⟨Z3620,Z6895,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z6962 u31 31),(R u1 Z18 1)⟩,⟨Z958,Z4674,Z958,Z958⟩,⟨(R u71 Z2019 71),Z5451,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2755,Z5797,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u102 102),Z3880,(R Z7238 u28 28),(R Z297 u102 102)⟩,⟨Z1193,Z4992,Z1193,Z1193⟩,⟨(R Z2236 u99 99),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2926,Z6184,Z2926,Z2926⟩⟩,⟨⟨(R u90 Z476 90),Z4240,(R (R Z7588 u28 28) u31 31),(R u90 Z476 90)⟩,⟨(R u90 Z1433 90),(R Z5119 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,Z5620,Z2348,Z2348⟩,⟨(R u62 Z3191 62),(R (R Z6544 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z677,(R (R Z4515 u38 38) u102 102),(R Z7763 u28 28),Z677⟩,⟨Z1762,Z5244,Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z5705,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3445,(R Z6829 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7003 u31 31),(R u1 Z37 1)⟩,⟨Z1041,(R Z4911 u84 84),Z1041,Z1041⟩,⟨(R Z2080 u102 102),Z5470,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z2800 126),Z5830,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4067 u93 93),(R Z7333 u28 28),(R u71 Z326 71)⟩,⟨Z1228,(R (R Z5010 u38 38) u102 102),Z1228,Z1228⟩,⟨Z2259,(R Z5559 u93 93),Z2259,Z2259⟩,⟨(R u121 Z2957 121),Z6272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4356,Z7623,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5150 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),Z5641,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3302 126),(R Z6636 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4543 u38 38) u102 102),(R Z7788 u31 31),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1827,(R (R Z5263 u38 38) u102 102),Z1827,Z1827⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z5725 u38 38) u102 102),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3515,(R Z6856 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R (R Z7088 u82 82) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4933,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2852,Z5866,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4110,(R Z7366 u31 31),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5031,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),(R Z5581 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6412 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4421,(R Z7705 u99 99),(R u76 Z582 76)⟩,⟨(R u80 Z1651 80),(R Z5183 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2453 u127 127),Z5663,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3333,Z6731,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z798 80),Z4583,(R Z7827 u99 99),(R u80 Z798 80)⟩,⟨(R Z1869 u99 99),Z5289,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2660 u99 99),(R (R Z5747 u38 38) u102 102),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3591,Z6880,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R Z7145 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4974 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z5519 u93 93),Z2177,Z2177⟩,⟨(R (R Z2900 u52 52) u64 64),Z6040,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4163 u84 84),(R (R Z7523 u28 28) u82 82),(R u65 Z424 65)⟩,⟨Z1375,(R Z5068 u84 84),Z1375,Z1375⟩,⟨(R Z2319 u61 61),(R (R Z5601 u38 38) u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6488 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4463,(R (R (R Z7739 u28 28) u31 31) u52 52),Z620⟩,⟨Z1712,(R Z5226 u93 93),Z1712,Z1712⟩,⟨(R u80 Z2490 80),Z5683,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3382,Z6758,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),Z4627,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5431,Z1923,Z1923⟩,⟨(R Z2714 u84 84),Z5769,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3644,(R Z6899 u52 52),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z6976,(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z4688,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2035,(R (R Z5456 u38 38) u102 102),Z2035,Z2035⟩,⟨Z2766,Z5805,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z311 7),Z3884,(R Z7253 u28 28),(R u7 Z311 7)⟩,⟨Z1200,Z4996,Z1200,Z1200⟩,⟨(R Z2240 u99 99),(R Z5542 u93 93),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2930,(R Z6200 u31 31),Z2930,Z2930⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4315 u93 93),(R Z7592 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2360 62),Z5625,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3195 126),(R (R Z6564 u28 28) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z683,(R (R Z4520 u38 38) u102 102),(R Z7767 u28 28),Z683⟩,⟨Z1779,Z5249,Z1779,Z1779⟩,⟨(R u121 Z2548 121),(R (R Z5711 u38 38) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,(R Z6840 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7008 u31 31),(R u1 Z41 1)⟩,⟨Z1053,(R Z4918 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2086 57),Z5475,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),Z5838,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4080 u38 38) u102 102),Z7340,(R u71 Z330 71)⟩,⟨Z1232,Z5015,Z1232,Z1232⟩,⟨Z2269,(R Z5563 u93 93),Z2269,Z2269⟩,⟨(R u121 Z2961 121),(R Z6288 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4371 u93 93),Z7639,(R u76 Z529 76)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R Z5157 u84 84),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R u63 Z2413 63),Z5647,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u126 Z3306 126),Z6660,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4554,(R (R Z7794 u31 31) u52 52),(R u71 Z746 71)⟩,⟨Z1836,Z5268,Z1836,Z1836⟩,⟨Z2613,(R (R Z5729 u38 38) u102 102),Z2613,Z2613⟩,⟨Z3525,(R Z6861 u52 52),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R Z7100 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1102,Z4953,Z1102,Z1102⟩,⟨Z2147,Z5504,Z2147,Z2147⟩,⟨Z2864,Z5964,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4116,Z7389,(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5043,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2285,Z5588,Z2285,Z2285⟩,⟨(R u57 Z3033 57),Z6428,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4427 u38 38) u102 102),(R Z7715 u99 99),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),(R Z5188 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z5667,Z2459,Z2459⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4592,Z7843,(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1894 u38 38),Z5301,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2664 u99 99),Z5754,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3596,(R Z6887 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R Z7150 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4979,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z5524 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2910,Z6057,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),(R Z4178 u84 84),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u65 Z431 65)⟩,⟨Z1388,(R Z5094 u84 84),Z1388,Z1388⟩,⟨Z2325,(R (R Z5605 u38 38) u102 102),Z2325,Z2325⟩,⟨Z3105,(R Z6497 u31 31),Z3105,Z3105⟩⟩,⟨⟨(R Z646 u93 93),Z4476,(R Z7744 u28 28),(R Z646 u93 93)⟩,⟨(R Z1734 u38 38),(R Z5231 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2497,Z5688,Z2497,Z2497⟩,⟨Z3388,(R Z6762 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z885 u26 26),Z4636,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1986 7),Z5437,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2718 u84 84),Z5774,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3651,Z6919,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z6926,(R u1 Z6 1)⟩,⟨Z919,Z4652,Z919,Z919⟩,⟨(R u7 Z1995 7),Z5444,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2740 u61 61),Z5783,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z270 u38 38),Z3873,Z7163,(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),Z4984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z5529 u93 93),Z2196,Z2196⟩,⟨Z2917,Z6080,Z2917,Z2917⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4199 u93 93),(R (R Z7548 u82 82) u99 99),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5110 u84 84) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,Z5611,Z2336,Z2336⟩,⟨(R Z3119 u122 122),Z6516,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z652,Z4492,(R (R Z7750 u28 28) u99 99),Z652⟩,⟨Z1752,Z5237,Z1752,Z1752⟩,⟨Z2507,Z5694,Z2507,Z2507⟩,⟨Z3422,(R (R Z6797 u31 31) u82 82),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z6990 u52 52),(R u65 Z29 65)⟩,⟨Z982,Z4722,Z982,Z982⟩,⟨Z2055,(R (R Z5461 u38 38) u102 102),Z2055,Z2055⟩,⟨Z2772,Z5820,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),Z3939,Z7268,(R u71 Z318 71)⟩,⟨Z1207,(R (R Z5003 u38 38) u102 102),Z1207,Z1207⟩,⟨Z2245,(R Z5549 u93 93),Z2245,Z2245⟩,⟨(R u57 Z2945 57),Z6244,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4328 u38 38) u102 102),(R Z7601 u31 31),(R u90 Z485 90)⟩,⟨(R u62 Z1510 62),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),Z5630,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3207 126),(R Z6584 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4528 u38 38) u102 102),(R (R Z7774 u31 31) u52 52),(R Z703 u94 94)⟩,⟨Z1791,Z5255,Z1791,Z1791⟩,⟨(R Z2581 u52 52),(R (R Z5717 u38 38) u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3498,(R (R Z6846 u28 28) u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,Z7030,(R u65 Z62 65)⟩,⟨(R Z1074 u93 93),Z4925,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2112 121),Z5483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2830 63),Z5848,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,(R (R Z7355 u28 28) u99 99),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),Z5021,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2274,(R Z5572 u93 93),Z2274,Z2274⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6364 u28 28) u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4386 u93 93),(R (R Z7688 u28 28) u31 31),(R u76 Z575 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5166 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2438,(R (R Z5655 u38 38) u102 102),Z2438,Z2438⟩,⟨Z3321,(R Z6704 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z788 80),Z4567,Z7808,(R u80 Z788 80)⟩,⟨Z1860,Z5275,Z1860,Z1860⟩,⟨(R Z2634 u52 52),(R (R Z5735 u38 38) u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3550,Z6870,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3829,(R (R Z7128 u28 28) u31 31),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),(R Z4966 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2159,(R Z5512 u93 93),Z2159,Z2159⟩,⟨(R Z2876 u127 127),(R Z5992 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,(R Z4144 u84 84),(R (R Z7503 u31 31) u82 82),Z387⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5059 u84 84) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2295,Z5593,Z2295,Z2295⟩,⟨(R u121 Z3058 121),Z6452,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4435,(R Z7728 u52 52),(R u76 Z592 76)⟩,⟨(R u1 Z1678 1),(R (R Z5211 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5674,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3357,(R Z6746 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z4608,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5418 u93 93),Z1911,Z1911⟩,⟨Z2697,Z5759,Z2697,Z2697⟩,⟨Z3617,(R Z6892 u31 31),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R (R Z6950 u31 31) u82 82),(R u1 Z14 1)⟩,⟨Z940,Z4663,Z940,Z940⟩,⟨(R u71 Z2012 71),Z5448,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),Z5792,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,Z3877,(R Z7179 u31 31),Z294⟩,⟨Z1182,Z4988,Z1182,Z1182⟩,⟨Z2209,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2209,Z2209⟩,⟨Z2923,Z6128,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4212 u38 38) u102 102),(R Z7578 u28 28),(R u76 Z470 76)⟩,⟨Z1427,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨Z2345,Z5617,Z2345,Z2345⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6532,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z673 u16 16),Z4502,(R Z7759 u28 28),(R Z673 u16 16)⟩,⟨(R Z1759 u102 102),Z5241,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2518 57),Z5700,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3430,(R Z6811 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R Z6996 u28 28),(R u65 Z34 65)⟩,⟨Z1030,(R (R Z4907 u84 84) u93 93),Z1030,Z1030⟩,⟨(R Z2077 u102 102),Z5466,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2783 62),Z5826,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4063,(R Z7288 u52 52),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5007 u38 38) u102 102),Z1222,Z1222⟩,⟨Z2253,(R Z5555 u93 93),Z2253,Z2253⟩,⟨(R u121 Z2954 121),(R Z6260 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4342,(R Z7614 u99 99),(R Z514 u12 12)⟩,⟨(R Z1600 u93 93),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2396 u102 102),Z5636,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z6596 u31 31) u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4539 u38 38) u102 102),(R (R (R Z7780 u31 31) u52 52) u99 99),(R u7 Z723 7)⟩,⟨Z1822,(R (R Z5260 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2589,(R (R Z5721 u38 38) u102 102),Z2589,Z2589⟩,⟨Z3505,(R Z6852 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,(R Z7043 u28 28),(R u65 Z68 65)⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5488,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2838,Z5860,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),Z4102,(R (R Z7360 u28 28) u52 52),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z5027,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),(R Z5577 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3020 57),Z6404,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4414 u93 93),(R Z7693 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5173 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2450 u127 127),(R (R Z5659 u38 38) u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3325,(R Z6724 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4578,(R Z7823 u99 99),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1866 u99 99),Z5286,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2644,(R (R Z5740 u38 38) u102 102),Z2644,Z2644⟩,⟨Z3575,Z6877,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3837,(R (R Z7135 u28 28) u52 52),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R Z4970 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5516 u93 93),Z2171,Z2171⟩,⟨Z2888,Z6016,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),(R Z4154 u84 84),(R (R Z7515 u82 82) u99 99),(R u1 Z402 1)⟩,⟨Z1369,(R Z5064 u84 84),Z1369,Z1369⟩,⟨Z2310,(R (R Z5598 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨Z606,Z4447,(R (R Z7736 u28 28) u31 31),Z606⟩,⟨(R u65 Z1703 65),(R Z5222 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2487 80),Z5680,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3375,(R Z6754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4615,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u102 102),(R Z5423 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2704,Z5765,Z2704,Z2704⟩,⟨Z3633,Z6896,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6965,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4680,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),Z5452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2758,Z5798,Z2758,Z2758⟩⟩,⟨⟨(R Z298 u102 102),Z3881,(R Z7249 u28 28),(R Z298 u102 102)⟩,⟨Z1195,Z4993,Z1195,Z1195⟩,⟨(R Z2237 u99 99),(R (R (R Z5538 u38 38) u93 93) u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2927,Z6188,Z2927,Z2927⟩⟩,⟨⟨(R u76 Z477 76),Z4243,(R Z7589 u28 28),(R u76 Z477 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5121 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2351 62),Z5621,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3192 62),(R Z6548 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4516 u38 38) u102 102),(R (R Z7764 u28 28) u52 52),(R u80 Z679 80)⟩,⟨(R Z1763 u102 102),Z5245,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z5708 u38 38) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3447,Z6834,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7004 u31 31),(R u1 Z38 1)⟩,⟨Z1046,(R Z4912 u84 84),Z1046,Z1046⟩,⟨Z2081,Z5471,Z2081,Z2081⟩,⟨(R u126 Z2803 126),Z5832,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4071,(R Z7334 u31 31),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5012,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2264 u12 12),(R Z5560 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2958 121),Z6276,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4358,Z7627,(R u76 Z522 76)⟩,⟨(R Z1604 u127 127),(R Z5152 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2407 63),Z5643,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3303 126),(R Z6644 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4546 u38 38) u102 102),(R (R Z7789 u31 31) u52 52),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1829,(R (R Z5264 u38 38) u102 102),Z1829,Z1829⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5726 u38 38) u102 102),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3517,Z6858,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R Z7090 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,Z4934,Z1092,Z1092⟩,⟨(R u121 Z2128 121),Z5496,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2854,Z5869,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),Z4111,(R Z7367 u31 31),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5034,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2282,(R Z5582 u93 93),Z2282,Z2282⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6416 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4422,Z7708,(R u80 (R u76 Z583 76) 80)⟩,⟨(R u80 Z1652 80),(R Z5184 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2454,Z5664,Z2454,Z2454⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z799 80),Z4584,(R (R Z7828 u52 52) u99 99),(R u80 Z799 80)⟩,⟨Z1870,Z5290,Z1870,Z1870⟩,⟨Z2661,(R (R Z5748 u38 38) u102 102),Z2661,Z2661⟩,⟨Z3593,(R Z6881 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,Z7147,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4975 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R (R (R Z5521 u38 38) u93 93) u102 102),Z2180,Z2180⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6048 u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4170 u84 84),(R (R (R Z7524 u28 28) u82 82) u99 99),(R u65 Z427 65)⟩,⟨Z1378,(R Z5069 u84 84),Z1378,Z1378⟩,⟨(R Z2320 u61 61),(R (R Z5602 u38 38) u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6492,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z621,Z4464,(R (R Z7740 u28 28) u31 31),Z621⟩,⟨Z1720,(R Z5228 u93 93),Z1720,Z1720⟩,⟨Z2491,Z5684,Z2491,Z2491⟩,⟨Z3384,Z6759,Z3384,Z3384⟩⟩,⟨⟨(R Z859 u82 82),Z4630,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1977,(R (R Z5432 u38 38) u102 102),Z1977,Z1977⟩,⟨(R Z2715 u84 84),Z5770,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z6978,(R u65 Z25 65)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨Z2047,(R (R Z5457 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2767,Z5809,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R Z7254 u28 28),(R u7 Z314 7)⟩,⟨Z1202,Z4997,Z1202,Z1202⟩,⟨(R Z2241 u99 99),(R Z5543 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z2935 57),Z6212,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4319,(R Z7593 u28 28),(R u76 Z481 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5133 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2364 62),Z5626,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3197 126),(R Z6568 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4523 u38 38) u102 102),(R (R Z7769 u31 31) u99 99),(R u80 Z689 80)⟩,⟨Z1787,Z5250,Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R (R Z5712 u38 38) u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3488,(R (R Z6841 u28 28) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7016 u99 99),(R u1 Z42 1)⟩,⟨Z1056,(R Z4919 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z5476,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),Z5840,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R Z7341 u52 52),(R u71 Z331 71)⟩,⟨(R Z1233 u84 84),Z5016,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2270,(R Z5564 u93 93),Z2270,Z2270⟩,⟨(R u121 Z2962 121),Z6292,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,(R Z4374 u93 93),(R (R Z7643 u28 28) u31 31),Z535⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5158 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2415 63),Z5648,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R Z3315 u127 127),Z6664,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4556,(R Z7798 u99 99),(R u71 Z748 71)⟩,⟨Z1855,Z5269,Z1855,Z1855⟩,⟨Z2626,(R (R Z5730 u38 38) u102 102),Z2626,Z2626⟩,⟨Z3528,(R Z6864 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,Z7102,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨Z2149,Z5506,Z2149,Z2149⟩,⟨(R Z2872 u127 127),(R Z5976 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4121 u84 84),Z7396,(R u71 Z367 71)⟩,⟨Z1341,Z5044,Z1341,Z1341⟩,⟨(R u76 Z2286 76),Z5589,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3034 57),Z6432,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4428 u38 38) u102 102),(R (R Z7716 u52 52) u99 99),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),(R Z5190 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),Z5668,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3351,(R Z6741 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4594,(R Z7844 u52 52),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1895 u38 38),Z5305,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2665 u99 99),Z5755,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3613,Z6888,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R Z7153 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4980 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u122 122),(R Z5525 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2911,Z6060,Z2911,Z2911⟩⟩,⟨⟨Z436,(R Z4182 u84 84),(R (R Z7531 u31 31) u82 82),Z436⟩,⟨Z1390,(R Z5097 u84 84),Z1390,Z1390⟩,⟨Z2326,(R (R Z5606 u38 38) u102 102),Z2326,Z2326⟩,⟨Z3114,(R Z6500 u31 31),Z3114,Z3114⟩⟩,⟨⟨Z647,Z4478,(R Z7745 u28 28),Z647⟩,⟨Z1736,(R Z5232 u93 93),Z1736,Z1736⟩,⟨(R u80 Z2498 80),Z5689,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3390,(R Z6772 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z887,Z4639,Z887,Z887⟩,⟨(R u7 Z1987 7),Z5438,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,Z5775,Z2719,Z2719⟩,⟨Z3661,Z6920,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34340 ok34340)
