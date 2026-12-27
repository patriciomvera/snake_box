import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s45544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 105564659515436) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 1130507971886301232) (lf 7181295691) (lf 7181295691)) (node (lf 9076870067985174806694) (lf 8191237165519779430438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 8633941017687197483062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 6125057697579801018376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 131957436235982)) (node (node (lf 47830836371475) (lf 1572928) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309031) (lf 9150621005030519259220) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 8560027917512914272268) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 123708011454621) (lf 105563585773596) (lf 123708011454621) (lf 123708011454621)) (node (lf 12886466742) (lf 1103509461987557396) (lf 12886466742) (lf 12886466742)) (node (lf 123710025179345) (lf 7969849206241004863510) (lf 123710025179345) (lf 123710025179345)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 8633995055385167888428) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1130534361507938372) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 7674737340853250474026) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 112163071557696) (lf 62125695672361) (lf 62125695672361)) (node (lf 696403) (lf 6494019600652427411464) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 221203) (lf 2031736) (lf 221203) (lf 221203)) (node (lf 1107989974220161174) (lf 9150666050922397696102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248956297302) (lf 6051225691885624573972) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 137455329968348)) (node (node (lf 12013854883) (lf 8855473069064303984668) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7674593216869081333786) (lf 15772475619) (lf 15772475619)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 100067638165556) (lf 7181017131) (lf 7181017131)) (node (lf 8707800064226900869260) (lf 1130534362850115672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411962027) (lf 8560262124484747264048) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 117661435084876) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510599237843) (lf 8191327221019652587528) (lf 121510599237843) (lf 121510599237843)) (lf 2056437)) (node (node (lf 10478020867438799912972) (lf 128657893703776) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1405189058732671028) (lf 1130522262853320712) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101305045) (lf 8191093040436098662420) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 95119098552453) (lf 100066832859176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1130512368859136032) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 8191327234213792120864) (lf 61029942616135) (lf 61029942616135)) (lf 3391797))) (node (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 8855392017465150701620) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 5682263782215928414216) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 7969930296323065118788) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 7674512144379207122956) (lf 52232775721031) (lf 52232775721031)) (lf 2007221)) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 499741) (lf 1130517865075179532) (lf 499741) (lf 499741)) (node (lf 778319) (lf 7969930269934786052116) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 100616656707747) (lf 8634112146776456478760) (lf 100616656707747) (lf 100616656707747)) (node (lf 1468229558850871362) (lf 1130507971215212582) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131407277777063) (lf 8781650068370359042084) (lf 131407277777063) (lf 131407277777063)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 8633941012189639344172) (lf 3288670245) (lf 3288670245)) (node (lf 129206509478091) (lf 1130525564072607792) (lf 129206509478091) (lf 129206509478091)) (node (lf 7047274537) (lf 7674755353052736733222) (lf 7047274537) (lf 7047274537))) (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 8191093033839028895752) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913457)) (node (node (lf 1252047979033116695) (lf 123158187999296) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638307680295) (lf 8634085150467459645526) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 7969759128750899150860) (lf 135804116066455) (lf 135804116066455)) (lf 1693419988264484952)) (node (node (lf 123158188531868) (lf 131951865233436) (lf 123158188531868) (lf 123158188531868)) (node (lf 35738356260913) (lf 1130493676490096662) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709890961569) (lf 8191327228716233981974) (lf 123709890961569) (lf 123709890961569)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 9150539918246993887276) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920055308) (lf 1130531063107223622) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136355080093864) (lf 8560262121186212380714) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5436219409) (lf 136349911810076) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 7969786148149640167432) (lf 14430150867) (lf 14430150867)) (lf 1085498367919587536)) (node (node (lf 10470252690) (lf 117661971955796) (lf 10470252690) (lf 10470252690)) (node (lf 4362526773) (lf 1130485978969063432) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930389) (lf 7305604288900155785236) (lf 136904298930389) (lf 136904298930389)) (lf 210014640652382)) (node (node (lf 8338730055520019054755) (lf 7084324435803647606824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570617411) (lf 1130511268944838682) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 8781650062872800903194) (lf 15772442787) (lf 15772442787)) (lf 3195179))) (node (node (node (lf 1188972292932182020) (lf 3285391) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498218) (lf 8781695110963702595632) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 82814444134824463330082835) (lf 105564659515436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 864788446778294416) (lf 136353133035596) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330785941) (lf 8781695088973470040072) (lf 121510330785941) (lf 121510330785941)) (lf 2023651)) (node (node (lf 88521223348365) (lf 131956831289446) (lf 88521223348365) (lf 88521223348365)) (node (lf 4093992987) (lf 1103463281961631756) (lf 4093992987) (lf 4093992987)) (node (lf 14832803997) (lf 8560054943508725055508) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 810742502202319010) (lf 116559507521576) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953868503918561476612) (lf 1130534359092019232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 7674593222366639472676) (lf 56631493189671) (lf 56631493189671)) (lf 3178809))) (node (node (node (lf 9887797121270329483268) (lf 3408249) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11068316686594672508964) (lf 8855401024664405458996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972619) (lf 8191020976244990836744) (lf 14966972619) (lf 14966972619)) (node (lf 7449960551) (lf 8191327255104513048646) (lf 7449960551) (lf 7449960551))) (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 131957099724906) (lf 3557187621) (lf 3557187621)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (lf 8121147447)) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 4094074925) (lf 1130485979774369812) (lf 4094074925) (lf 4094074925)) (node (lf 15034212566) (lf 7010456384819777716246) (lf 15034212566) (lf 15034212566)) (lf 3244303)) (node (node (lf 100066833784994) (lf 7084360466799689891884) (lf 100066833784994) (lf 100066833784994)) (node (lf 118211393151171) (lf 1130525563401519142) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 8560054953404329705510) (lf 131407143526599) (lf 131407143526599)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 116559775957036) (lf 7046766629) (lf 7046766629)) (node (lf 113263389532354) (lf 1130512370872401982) (lf 113263389532354) (lf 113263389532354)) (node (lf 8121098345) (lf 8560226090190170095654) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695889) (lf 92369446043676) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 7896125297933001785398) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 7231871349203642138632) (lf 132506252353681) (lf 132506252353681)) (lf 1657386792662138928)) (node (node (lf 14362534034) (lf 136352327729216) (lf 14362534034) (lf 14362534034)) (node (lf 105015642841239) (lf 8855491115348650704982) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 8781505939988143390732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521933528)) (node (node (lf 2617548835) (lf 8633995046589074866204) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 1130507970141470742) (lf 4362477601) (lf 4362477601)) (node (lf 1013431976714764448) (lf 6051252716781923729434) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293473))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 8855446056262632734764) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121509793849541) (lf 1130531063375659082) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 7305793455477668479024) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14026940557) (lf 105564391079976) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 9150539929242110165056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134419) (lf 7453367386077380771848) (lf 14430134419) (lf 14430134419)) (lf 1085497268139327664)) (node (node (lf 18143888236557) (lf 131955623329876) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705079) (lf 1130494775062216712) (lf 8120705079) (lf 8120705079)) (node (lf 136354476007638) (lf 6125039689778361270292) (lf 136354476007638) (lf 136354476007638)) (lf 1720439936224313406)) (node (node (lf 3557105701) (lf 8264916056523206393896) (lf 3557105701) (lf 3557105701)) (node (lf 14161584323) (lf 1130525562596212762) (lf 14161584323) (lf 14161584323)) (node (lf 7046996005) (lf 8560036935707285307424) (lf 7046996005) (lf 7046996005)) (lf 3457325))) (node (node (node (lf 145138219352073) (lf 3408241) (lf 145138219352073) (lf 145138219352073)) (node (lf 128654404575394) (lf 131953475846196) (lf 128654404575394) (lf 128654404575394)) (node (lf 7449747535) (lf 6124949611188743929864) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 7969885257028256448574) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564830864) (lf 131955623329876) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (lf 2056403)) (node (node (lf 720662262378037388) (lf 136355548954736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3422904347) (lf 1130491476795719692) (lf 3422904347) (lf 3422904347)) (node (lf 6510338135) (lf 7674728321559367811092) (lf 6510338135) (lf 6510338135)) (lf 3211529)) (node (node (lf 810742502202318980) (lf 128654135607336) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954875284410613892) (lf 1130507971080994852) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65427854647335) (lf 7305703376888051138596) (lf 65427854647335) (lf 65427854647335)) (lf 3359035))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 9150593965840568942644) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8559964864919107715080) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 8191327260602071187536) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136283269) (lf 1490998) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661720085) (lf 8855473095452583051340) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 8191029985643268849676) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 53330676293663) (lf 8264952078723155656732) (lf 53330676293663) (lf 53330676293663)) (node (lf 532543) (lf 1130496974890811412) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 6272640665065582018582) (lf 1843297) (lf 1843297)) (lf 3522835)) (node (node (lf 126456052375714) (lf 8264952087519248678956) (lf 126456052375714) (lf 126456052375714)) (node (lf 117661570228418) (lf 1130507971483648042) (lf 117661570228418) (lf 117661570228418)) (node (lf 135805726941351) (lf 7969786164642314584102) (lf 135805726941351) (lf 135805726941351)) (lf 3375437)))) (node (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 128654404042796) (lf 57727649128457) (lf 57727649128457)) (node (lf 128656686538946) (lf 1130525565012131902) (lf 128656686538946) (lf 128656686538946)) (node (lf 13282196226605860044840) (lf 8781650069469870669862) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8855473083357955145782) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 7969741112153366380552) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507192107185)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8855491120846208843872) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8560289126291302236172) (lf 53332287348821) (lf 53332287348821)) (lf 2056429)) (node (node (lf 11476967587) (lf 8634031075386093895708) (lf 11476967587) (lf 11476967587)) (node (lf 12953567408) (lf 1130525562327777302) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 6272640667264605274138) (lf 1859683) (lf 1859683)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915941000) (lf 9150620983040286703660) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098538) (lf 7674755358550294872112) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879587985) (lf 117659019165736) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 8855491103254022799424) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531272257522516036) (lf 8560181037701221892104) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 811091)) (node (node (lf 33537319477269) (lf 128657222615126) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120606761) (lf 1130511267736879112) (lf 8120606761) (lf 8120606761)) (node (lf 5570650139) (lf 6493992585651732906004) (lf 5570650139) (lf 5570650139)) (lf 3219847)) (node (node (lf 95119098552483) (lf 9150359772062875484200) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235342531) (lf 1130494776672829472) (lf 15235342531) (lf 15235342531)) (node (lf 195719646969892) (lf 8191210140623480274976) (lf 195719646969892) (lf 195719646969892)) (lf 3244337))) (node (node (node (lf 92368641532036) (lf 3506545) (lf 92368641532036) (lf 92368641532036)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 8191327250706466537534) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 136353804124246) (lf 450611) (lf 450611)) (node (lf 9002984002601856041108) (lf 7010429357724455305228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1728691)) (node (node (lf 990879889489035404) (lf 8264898035527627112476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1414163271698956314) (lf 1130500272888872972) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 6510338135) (lf 8781532965983954173972) (lf 6510338135) (lf 6510338135)) (lf 3326217)) (node (node (lf 10847144907794660253730) (lf 8265096200508301541416) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 116561924366468) (lf 1130525563267301412) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608643271) (lf 8781505953182282924068) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 774704907479523460) (lf 3391869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304007577765) (lf 9150639001836842729524) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 6051252706886319079432) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 8560289168072744091736) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 126456051843126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566751380) (lf 9150548947436481200212) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 6051252709085342334988) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975)) (node (node (lf 87046201075363972919820304) (lf 9150395794262824747036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 516127) (lf 1130514567077117972) (lf 516127) (lf 516127)) (node (lf 53332287299617) (lf 8781397859094644441110) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)) (node (node (lf 22542605918217) (lf 7084369473998944649260) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 1130517867088445482) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266394278) (lf 7969849215037097885734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 7527136367765052981292) (lf 2751782921) (lf 2751782921)) (node (lf 7181262915) (lf 1130512369932877872) (lf 7181262915) (lf 7181262915)) (node (lf 1908841) (lf 7674737338654227218470) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 8855301946572114755638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078771728) (lf 6272631650169745866760) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 131407344877774)) (node (node (lf 1252030385236402194) (lf 112163071557696) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4228309015) (lf 9150639019429028773972) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 8191102043237306908684) (lf 135804653068487) (lf 135804653068487)) (lf 8121147497)) (node (node (lf 123708011454609) (lf 8633941003393546321948) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564854) (lf 1130534358286712852) (lf 1564854) (lf 1564854)) (node (lf 123710025179297) (lf 8191210135125922136086) (lf 123710025179297) (lf 123710025179297)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 9150503889449974857772) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 1130514570432561222) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549880550) (lf 8191291210914331230250) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 7969759126551875895304) (lf 5704933395) (lf 5704933395)) (lf 132507057856689)) (node (node (lf 10470252690) (lf 128656551526476) (lf 10470252690) (lf 10470252690)) (node (lf 1107986125593821334) (lf 9150666053121420951658) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 6125012668180596998164) (lf 123709622509781) (lf 123709622509781)) (lf 7986864191)) (node (node (lf 15235080355) (lf 9150638988642703196188) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1130496975293464602) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8781397861293667696666) (lf 15504007363) (lf 15504007363)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 3154468899) (lf 8633895980591412068404) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132620) (lf 1130531064717836382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411765419) (lf 8781623053369664536624) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 123158993305676) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307530437) (lf 8560262102494514708488) (lf 119311307530437) (lf 119311307530437)) (lf 2007267)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058732671016) (lf 1130525561388253192) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 15101305037) (lf 7969741118750436147220) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 99517145063557) (lf 8633895973994342301736) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704818755) (lf 1130514567882424352) (lf 5704818755) (lf 5704818755)) (node (lf 61029942616103) (lf 8560262115688654241824) (lf 61029942616103) (lf 61029942616103)) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3539315) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9150539922645040398388) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 5903624711100845686792) (lf 14966989007) (lf 14966989007)) (node (lf 7584211051) (lf 8191327254005001420868) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 128658296356966) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 7969660049559096819724) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 4362575925) (lf 1130525561656688652) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 8191291198819703324692) (lf 778271) (lf 778271)) (lf 3326221)) (node (node (lf 127004935774371) (lf 8855473075661373751336) (lf 127004935774371) (lf 127004935774371)) (node (lf 1468229559387742274) (lf 1130512369261789222) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 135805324288199) (lf 6494019617145101828134) (lf 135805324288199) (lf 135805324288199)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 8855301941074556616748) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1130531061630828592) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642343) (lf 8191264187117543702566) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 8560027915313891016712) (lf 132506252353741) (lf 132506252353741)) (lf 62129856716849)) (node (node (lf 10256777044239291965458) (lf 126456722931776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638307581975) (lf 8855446079352376918102) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 7674638245168773726220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775456473)) (node (node (lf 1008911880453062800) (lf 136349911810076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362592305) (lf 1130494776001740822) (lf 4362592305) (lf 4362592305)) (node (lf 123709890896033) (lf 8560262110191096102934) (lf 123709890896033) (lf 123709890896033)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289445) (lf 8265105209906579554348) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 1130534361642156102) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465768) (lf 8781695107665167712298) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191848) (lf 136352327729216) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916739) (lf 8191147077034557440008) (lf 14295916739) (lf 14295916739)) (lf 1085498367919587504)) (node (node (lf 1269906) (lf 123159530176596) (lf 1269906) (lf 1269906)) (node (lf 3691421737) (lf 1130488177992351752) (lf 3691421737) (lf 3691421737)) (node (lf 123159866687700) (lf 7969687075554907602964) (lf 123159866687700) (lf 123159866687700)) (lf 210014640652350)) (node (node (lf 1351717) (lf 94569274638376) (lf 1351717) (lf 1351717)) (node (lf 6644359235) (lf 1130512368456482842) (lf 6644359235) (lf 6644359235)) (node (lf 1053968771877191842) (lf 8781695098869074690074) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3244331))) (node (node (node (lf 145136608681988) (lf 3309935) (lf 145136608681988) (lf 145136608681988)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 5682227753418909384712) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234301610) (lf 7674728344649111994430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 1409068) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863656) (lf 123159530176596) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (lf 2023635)) (node (node (lf 121506840682645) (lf 136354877866086) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228276267) (lf 1130484879725854732) (lf 4228276267) (lf 4228276267)) (node (lf 14832738461) (lf 7231916391796985692180) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 117659019165736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747289283) (lf 1130494776941264932) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 8191102056431446442020) (lf 65428391780423) (lf 65428391780423)) (lf 3227961))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316684945203691532) (lf 9150548929844295155764) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040714443) (lf 8559955857719852957704) (lf 16040714443) (lf 16040714443)) (node (lf 7449960527) (lf 8560262136579375169606) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339626117) (lf 131953475846196) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074917) (lf 136355146301546) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 6051207673089068548108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974951)) (node (node (lf 6375596055) (lf 98966515908636) (lf 6375596055) (lf 6375596055)) (node (lf 4094074909) (lf 1130488178797658132) (lf 4094074909) (lf 4094074909)) (node (lf 15034212558) (lf 6272631657866327261206) (lf 15034212558) (lf 15034212558)) (lf 3260687)) (node (node (lf 126455112851618) (lf 98967589650476) (lf 126455112851618) (lf 126455112851618)) (node (lf 127007486173379) (lf 1130531060959739942) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 8781415882289246978086) (lf 131407143526567) (lf 131407143526567)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 117659287601196) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576194228418) (lf 1130514569895690302) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7584161833) (lf 8191327237512327004198) (lf 7584161833) (lf 7584161833))) (node (node (lf 1687696) (lf 94568469331996) (lf 1687696) (lf 1687696)) (node (lf 4228243499) (lf 8486421108292781178934) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 7305658325498614562824) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1657386792259289136)) (node (node (lf 117659959222418) (lf 1671244) (lf 117659959222418) (lf 117659959222418)) (node (lf 100617327796375) (lf 9150639020528540401750) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 8781541968785162420236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905574121688)) (node (node (lf 2885984291) (lf 7896161312436369653788) (lf 2885984291) (lf 2885984291)) (node (lf 11806208975238779502624) (lf 1130512368188047382) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1013431976714698912) (lf 6125039693076896153626) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957412) (lf 9150593961442522431532) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713566560397) (lf 1130534361910591562) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076604459) (lf 7674728336952530599984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 1376296) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645356941328) (lf 8634112159970596012096) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 963886882651390098) (lf 7674728314962298044424) (lf 963886882651390098) (lf 963886882651390098)) (lf 974947)) (node (node (lf 33537319477275) (lf 136353669906516) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120623145) (lf 1130496974085505032) (lf 8120623145) (lf 8120623145)) (node (lf 136354476007636) (lf 7010483405318030360596) (lf 136354476007636) (lf 136354476007636)) (lf 3162371)) (node (node (lf 3557138469) (lf 8486276985408123666472) (lf 3557138469) (lf 3557138469)) (node (lf 15235326147) (lf 1130531060154433562) (lf 15235326147) (lf 15235326147)) (node (lf 195720049868868) (lf 7969786161343779700768) (lf 195720049868868) (lf 195720049868868)) (lf 3522861))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 92918464454789) (lf 92918464454789)) (node (lf 15704883371) (lf 136351522422836) (lf 15704883371) (lf 15704883371)) (node (lf 5302214727) (lf 6272523563778688778248) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 7969930293024530235454) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403111059) (lf 128654404042796) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 6124985642184786214924) (lf 121510330671253) (lf 121510330671253)) (lf 2056371)) (node (node (lf 990879889489084564) (lf 6346436651858344083484) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1414164371881738282) (lf 1130493675819008012) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794719) (lf 7969876226739257507860) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 112163408068740) (lf 1130512369127571492) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798918) (lf 7969786163542802956324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 8634112153373526245428) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 5903651732698609958920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 8560262142076933308496) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464594523139899412) (lf 9150621000632472748108) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881991) (lf 6051225687487578062860) (lf 122610110881991) (lf 122610110881991)) (lf 16712130791)) (node (node (lf 53330676293661) (lf 8486313007608072929308) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592311) (lf 1130500273425743892) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 7453232285785140805654) (lf 53332690018385) (lf 53332690018385)) (lf 3195157)) (node (node (lf 1384489) (lf 8486313016404165951532) (lf 1384489) (lf 1384489)) (node (lf 126457663250626) (lf 1130511270018580522) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)))) (node (node (node (node (lf 106663500726404) (lf 3318163) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046766601) (lf 131952938975276) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 1130531062570352702) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 8781695105466144456742) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 1277980) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855491097756464660534) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898653840) (lf 8191102041038283653128) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507192074449)) (node (node (lf 1946378259) (lf 1884262) (lf 1946378259) (lf 1946378259)) (node (lf 135801968320663) (lf 9150666047623862812768) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 8781695091172493295628) (lf 66526426882133) (lf 66526426882133)) (lf 2056413)) (node (node (lf 12013838499) (lf 8265105201110486532124) (lf 12013838499) (lf 12013838499)) (node (lf 12953567392) (lf 1130534358420930582) (lf 12953567392) (lf 12953567392)) (node (lf 843875) (lf 7010510430214329516058) (lf 843875) (lf 843875)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8855491092258906521644) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1103503968992739416) (lf 130305886822541) (lf 130305886822541)) (node (lf 1630361895557480490) (lf 7969930285327948841008) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027071633) (lf 123156577386536) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 9150639008433912496192) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 7674755336560062316552) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 811059)) (node (node (lf 33537319477261) (lf 131955757547606) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705065) (lf 1130512367248523272) (lf 8120705065) (lf 8120705065)) (node (lf 190221820510282) (lf 7231862348601457147924) (lf 190221820510282) (lf 190221820510282)) (lf 3227907)) (node (node (lf 99517145063587) (lf 7084360464600666636328) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 1130496975696117792) (lf 14161633475) (lf 14161633475)) (node (lf 195720049623076) (lf 8560145022098342395936) (lf 195720049623076) (lf 195720049623076)) (lf 3260721))) (node (node (node (lf 11275411588) (lf 3359091) (lf 11275411588) (lf 11275411588)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 7674476113383164837896) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 8781623061066245931070) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 126458870415456) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056518695862450)) (node (node (lf 2214846491) (lf 8633832917002489233436) (lf 2214846491) (lf 2214846491)) (node (lf 532541) (lf 1130507969470382092) (lf 532541) (lf 532541)) (node (lf 53332690001951) (lf 7969885233938512265236) (lf 53332690001951) (lf 53332690001951)) (lf 3178765)) (node (node (lf 10847144912192706764834) (lf 8486466136592473571368) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 7674728330355460833316) (lf 128108608643239) (lf 128108608643239)) (lf 3178821))) (node (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 6125039683181291503624) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957436268774) (lf 8781650096957661364312) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822230220957683957892) (lf 128655075131446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 8634085149367948017748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 6125039685380314759180) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943)) (node (node (lf 10625756967207516225552) (lf 7084369465202851627036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12886466742) (lf 1130517865612050452) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401457315920) (lf 6494019608349008805910) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227927)) (node (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1130525563669954602) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 8191210143922015158310) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244369))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 7822284272944942678060) (lf 7046766631) (lf 7046766631)) (node (lf 12175328513094859710530) (lf 1130514568956166192) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 7584161895) (lf 8191246172719034187814) (lf 7584161895) (lf 7584161895))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 9150449851752004452406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 6493992579054663139336) (lf 123709085573325) (lf 123709085573325)) (lf 1974385)) (node (node (lf 1252047977422446610) (lf 116561118134336) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3691307031) (lf 9150666041026793046100) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 8560036924712169029644) (lf 122609976533143) (lf 122609976533143)) (lf 8121147481)) (node (node (lf 105563922071696) (lf 116558702215196) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581121) (lf 1130488178931875862) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 8781505945485701529622) (lf 123710025113761) (lf 123710025113761)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289447) (lf 8265096202707324796972) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495239061920104460) (lf 1130517868967493702) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1117024664621465768) (lf 8781587021274110623786) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3288604689) (lf 128653330300956) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 117660629778496) (lf 62125695672337) (lf 62125695672337)) (node (lf 712787) (lf 8560054936911655288840) (lf 712787) (lf 712787)) (lf 132507057660081)) (node (node (lf 10470252690) (lf 131955086458956) (lf 10470252690) (lf 10470252690)) (node (lf 1107989974220062870) (lf 1130480481410842632) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043093) (lf 7010456383720266088468) (lf 136903762043093) (lf 136903762043093)) (lf 7986733119)) (node (node (lf 12013887651) (lf 6641602578033813061672) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1130500273828397082) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8191327230915257237530) (lf 15504007331) (lf 15504007331)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 105565196386356) (lf 7181033515) (lf 7181033515)) (node (lf 8707854107422429315212) (lf 1130534363252768862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207851638955) (lf 8560289146082511536176) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 98967589650476) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 126457528238156) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530389) (lf 8560289124092278980616) (lf 119311307530389) (lf 119311307530389)) (lf 2007219)) (node (node (lf 88521223397517) (lf 136354475212896) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228358187) (lf 1130531058946473992) (lf 4228358187) (lf 4228358187)) (node (lf 15101304989) (lf 8560036929110215540756) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 99517413499013) (lf 105564391079976) (lf 99517413499013) (lf 99517413499013)) (node (lf 5704884293) (lf 1130517866417356832) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 8560289137286418513952) (lf 57731273252903) (lf 57731273252903)) (lf 3473717))) (node (node (node (lf 9887652997286160605188) (lf 3252619) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538393350181) (lf 8265105214304626065460) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040730831) (lf 6493920521460625080328) (lf 16040730831) (lf 16040730831)) (node (lf 7584211047) (lf 8560262135479863541828) (lf 7584211047) (lf 7584211047))) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 8191020978444014092300) (lf 52232641470535) (lf 52232641470535)) (lf 991351)) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 4362575917) (lf 1130531059214909452) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162959) (lf 8191327227616722354196) (lf 123710025162959) (lf 123710025162959)) (lf 3162383)) (node (node (lf 127005875314855) (lf 8855491090059883266088) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229559387799623) (lf 1130514568285077542) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 135805324288167) (lf 7010528451209908797478) (lf 135805324288167) (lf 135805324288167)) (lf 3260743)))) (node (node (node (node (lf 1161964990027153412) (lf 3408215) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 57727649128485) (lf 9150449846254446313516) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509461699) (lf 1130534360165761072) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454243881) (lf 8560199068592405823526) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 6272640657369000624136) (lf 123709085556881) (lf 123709085556881)) (lf 62129454063665)) (node (node (lf 118209782145171) (lf 128655746220096) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170161703) (lf 9150593984532266614870) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191327264458147414166) (lf 7969786150348663422988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708437736)) (node (node (lf 123158188531856) (lf 8265060165114212745244) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362592289) (lf 1130496975025029142) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 8781650060673777647638) (lf 123709622460577) (lf 123709622460577)) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 8634040091381441675308) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 1130517869235929162) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549880488) (lf 7969849220534656024624) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 8265060184905422045248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 8560081958509419560968) (lf 14295916691) (lf 14295916691)) (lf 1085498367919390896)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (node (lf 8120623157) (lf 1130491476527284232) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 8191048004439824875540) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 210014640521278)) (node (node (lf 3557072931) (lf 7822194198753371848744) (lf 3557072931) (lf 3557072931)) (node (lf 13356277955) (lf 1130514567479771162) (lf 13356277955) (lf 13356277955)) (node (lf 7047241797) (lf 6125057710773940551712) (lf 7047241797) (lf 7047241797)) (lf 3309867))) (node (node (node (lf 1188972292932182020) (lf 3342703) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11544125602) (lf 123157382692916) (lf 11544125602) (lf 11544125602)) (node (lf 5436465223) (lf 5903588682303826657288) (lf 5436465223) (lf 5436465223)) (node (lf 9224435015574619766954) (lf 7969876249829001691198) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 126458065109076) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121510599237829) (lf 5682263784414951669772) (lf 121510599237829) (lf 121510599237829)) (lf 2023603)) (node (node (lf 121506840682637) (lf 131957099724906) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228276251) (lf 1130485979237498892) (lf 4228276251) (lf 4228276251)) (node (lf 1008927826794610844) (lf 7969786154746709934100) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3383707)) (node (node (lf 810740302977712260) (lf 123156577386536) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747289221) (lf 1130496975964553252) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 8560036937906308562980) (lf 65428391780391) (lf 65428391780391)) (lf 3277113))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 8486511179185817124916) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 7449927759) (lf 8781695123058330501190) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074901) (lf 136355548954736) (lf 4094074901) (lf 4094074901)) (node (lf 122610110882003) (lf 6272568601973985820684) (lf 122610110882003) (lf 122610110882003)) (lf 974935)) (node (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 4094009373) (lf 1130491477332590612) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340878) (lf 6493992586751244533782) (lf 123160269340878) (lf 123160269340878)) (lf 3293455)) (node (node (lf 1035927981128999074) (lf 7822230229749414133804) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 127008023044291) (lf 1130534359494672422) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 7231916401692590342182) (lf 127008828350631) (lf 127008828350631)) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 123156845821996) (lf 3288670217) (lf 3288670217)) (node (lf 128656686547147) (lf 1130517868430622782) (lf 128656686547147) (lf 128656686547147)) (node (lf 8121032745) (lf 8560262118987189125158) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8633995060882726027318) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7453232278088559411208) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192107241)) (node (node (lf 14362787991) (lf 1736788) (lf 14362787991) (lf 14362787991)) (node (lf 105015642742935) (lf 8855473106447699329120) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8191327223218675843084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056427)) (node (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1130514567211335702) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 7010483408616565243930) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8634112148975479734316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 1130525566220091472) (lf 130305886871693) (lf 130305886871693)) (node (lf 58830516477995) (lf 7453376415266868084784) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 112161460944936) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766697) (lf 8855473088855513284672) (lf 106114751766697) (lf 106114751766697)) (node (lf 46734814781461) (lf 7674737322161552801800) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 15944730714125) (lf 123159664394326) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362510377) (lf 1130500272620437512) (lf 4362510377) (lf 4362510377)) (node (lf 6376022091) (lf 7969714097152671875092) (lf 6376022091) (lf 6376022091)) (lf 3187075)) (node (node (lf 3557072901) (lf 8633850937998068514856) (lf 3557072901) (lf 3557072901)) (node (lf 13624729795) (lf 1130534358689366042) (lf 13624729795) (lf 13624729795)) (node (lf 195720049868836) (lf 7674701306558673305632) (lf 195720049868836) (lf 195720049868836)) (lf 3178801))) (node (node (node (lf 92368641532036) (lf 3457393) (lf 92368641532036) (lf 92368641532036)) (node (lf 128654404575394) (lf 8265060178308352278580) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989323) (lf 6493884492663606050824) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 8191291221909447508030) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 6272559594774731063308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1859795)) (node (node (lf 990879889489084556) (lf 6641584557038233780252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1414164371881738266) (lf 1130494775330652172) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 6510338079) (lf 8191237155624174780436) (lf 6510338079) (lf 6510338079)) (lf 3260681)) (node (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (node (lf 116561454579844) (lf 1130514568150859812) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 8191147092427720228900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 8855473082258443518004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7969687068957837836296) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8781623070961850581072) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 9150666036628746534988) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 6125012663782550487052) (lf 122610110881943) (lf 122610110881943)) (lf 16712130775)) (node (node (lf 10625612834976808796176) (lf 8633886960198017777692) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592287) (lf 1130507970007253012) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 7969741119849947774998) (lf 53332690018337) (lf 53332690018337)) (lf 3227925)) (node (node (lf 26940786663461) (lf 8633886968994110799916) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200121538) (lf 1130512369530224682) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805189808295) (lf 8781442903887011250214) (lf 135805189808295) (lf 135805189808295)) (lf 3490125)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 136350985551916) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 1130534361105285182) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 7969786166841337839658) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957261) (lf 112160655638556) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (lf 132507192074417)) (node (node (lf 237595) (lf 1917034) (lf 237595) (lf 237595)) (node (lf 855784546461073558) (lf 8855491124144743727206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 5682272796012252938260) (lf 66526963769431) (lf 66526963769431)) (lf 2007277)) (node (node (lf 15235063971) (lf 9150548916650155622428) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 1130491477735243802) (lf 106115624206496) (lf 106115624206496)) (node (lf 876643) (lf 7231871359099246788634) (lf 876643) (lf 876643)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 9150638997438796218412) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1103509466550960216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407546245323) (lf 8191291214212866113584) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027202705) (lf 126455112319016) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 9150666030031676768320) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 8560199052099731406856) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 679987)) (node (node (lf 10478020867438799962132) (lf 136353804124246) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405158271735988264) (lf 1130514566271811592) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 190221820510234) (lf 7305649324896429572116) (lf 190221820510234) (lf 190221820510234)) (lf 3252619)) (node (node (lf 99517413499043) (lf 98967321215016) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 1130500274231050272) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8781505950983259668512) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 11275468937) (lf 3391859) (lf 11275468937) (lf 11275468937)) (node (lf 33538393350187) (lf 8265096207105371308084) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 7969624018563054534664) (lf 7449862223) (lf 7449862223)) (node (lf 1080994218401956012) (lf 8560289153779092930622) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 1474612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 128657893703776) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 7305577262904345001996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2040053)) (node (node (lf 2214846487) (lf 8855193845887406506012) (lf 2214846487) (lf 2214846487)) (node (lf 499765) (lf 1130512367516958732) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 8191246162823429537812) (lf 6510338079) (lf 6510338079)) (lf 3195149)) (node (node (lf 10847144912193109426215) (lf 8634085125178692206632) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 56630687883331) (lf 1130496976098770982) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 8191291207615796346916) (lf 135805726957799) (lf 135805726957799)) (lf 3293509))) (node (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 8191075019440519381000) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080995317913796814) (lf 8781695132953935151192) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087519248516) (lf 131953610063926) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134152566636692) (lf 9150593983432754987092) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976631495) (lf 7010483400919983849484) (lf 122609976631495) (lf 122609976631495)) (lf 16577650871)) (node (node (lf 106113677893777) (lf 7527091322972686172188) (lf 106113677893777) (lf 106113677893777)) (node (lf 12886466742) (lf 1103500665894404116) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401457315872) (lf 7010528442413815775254) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277079)) (node (node (lf 3288670247) (lf 8633895976193365557292) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 1130531061228175402) (lf 5167996995) (lf 5167996995)) (node (lf 9076843046387410583718) (lf 8781505954281794551846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293521))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 8486367059599694495788) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1130517867491098672) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032807) (lf 8560181054193896308774) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 112162400469046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 7674584199774221926408) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 1252047979033059346) (lf 117660629778496) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 7986405415) (lf 8486511197877514797142) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068439) (lf 8781397853597086302220) (lf 135804653068439) (lf 135804653068439)) (lf 8121032793)) (node (node (lf 123156108116112) (lf 128653330300956) (lf 123156108116112) (lf 123156108116112)) (node (lf 4362592317) (lf 1130491477466808342) (lf 4362592317) (lf 4362592317)) (node (lf 123709890961617) (lf 8191291199919214952470) (lf 123709890961617) (lf 123709890961617)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 8486457131592242069548) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495237412451287052) (lf 1130525565549002822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957033582760) (lf 8191327239711350259754) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151123) (lf 8781415865796572561416) (lf 5839151123) (lf 5839151123)) (lf 132506789224625)) (node (node (lf 1278107) (lf 136353133035596) (lf 1278107) (lf 1278107)) (node (lf 9076653868811560468630) (lf 1130484879457419272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 7231817312605183361044) (lf 136904298930391) (lf 136904298930391)) (lf 7449862207)) (node (node (lf 15235113123) (lf 6715389554328785485864) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1130507970409906202) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 8560262112390119358490) (lf 15772442819) (lf 15772442819)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 7181000739) (lf 112162266251316) (lf 7181000739) (lf 7181000739)) (node (lf 8707854109071898083468) (lf 1130534363923857512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234498250) (lf 8781650074967428808752) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 128656551526476) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330785989) (lf 8781650052977196253192) (lf 121510330785989) (lf 121510330785989)) (lf 2056439)) (node (node (lf 86322065875085) (lf 128658296356966) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228358171) (lf 1130534357481406472) (lf 4228358171) (lf 4228358171)) (node (lf 14832804045) (lf 7969759133148945661972) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 112161460944936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704818693) (lf 1130525562998865952) (lf 5704818693) (lf 5704818693)) (node (lf 61029808365607) (lf 6494001601647080685604) (lf 61029808365607) (lf 61029808365607)) (lf 3522869))) (node (node (node (lf 9887797112474236461060) (lf 3375481) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941055082509) (lf 8486466143189543338036) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 7969660047360073564168) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 8781695121958818873412) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 8559955859918876213260) (lf 65427317907527) (lf 65427317907527)) (lf 8121147495)) (node (node (lf 6375596059) (lf 8633850931400998748188) (lf 6375596059) (lf 6375596059)) (node (lf 4362575901) (lf 1130534357749841932) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 8560262109091584475156) (lf 123160269340878) (lf 123160269340878)) (lf 3211535)) (node (node (lf 127005875298467) (lf 6715425585324827770924) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736550504854511682) (lf 1130517866820010022) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608413863) (lf 8191120071929467584550) (lf 128108608413863) (lf 128108608413863)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 1053955576194228418) (lf 1130511271360757822) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500754985) (lf 8191291208715307974694) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1216014783430770704) (lf 3506559) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 6494001586253917896712) (lf 132505178579089) (lf 132505178579089)) (lf 1657386792662138960)) (node (node (lf 12215050386) (lf 131954281152576) (lf 12215050386) (lf 12215050386)) (node (lf 105015642841255) (lf 9150621006130030886998) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 8781442889593360089100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905708437720)) (node (node (lf 1335331) (lf 8486421093999130017820) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 1130500273559961622) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 8781695096670051434518) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 9150548925446248644652) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082829) (lf 1130525565817438282) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 8781505959779352690736) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 100066832859176) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 8486457142587358347328) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 7969849198544423469064) (lf 14430134467) (lf 14430134467)) (lf 1085498367650955440)) (node (node (lf 18143888236565) (lf 128657088397396) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362526761) (lf 1130493675550572552) (lf 4362526761) (lf 4362526761)) (node (lf 136354006221012) (lf 6051252713483388846100) (lf 136354006221012) (lf 136354006221012)) (lf 210014103650366)) (node (node (lf 3020234789) (lf 7895981175048344272936) (lf 3020234789) (lf 3020234789)) (node (lf 13624713411) (lf 1130517866014703642) (lf 13624713411) (lf 13624713411)) (node (lf 6644342821) (lf 8191093047033168429088) (lf 6644342821) (lf 6644342821)) (lf 3326251))) (node (node (node (lf 145138219294724) (lf 3375473) (lf 145138219294724) (lf 145138219294724)) (node (lf 128654404575394) (lf 126455917625396) (lf 128654404575394) (lf 128654404575394)) (node (lf 6376005711) (lf 6051162634893771505672) (lf 6376005711) (lf 6376005711)) (node (lf 9224444022773874507946) (lf 8781532989073698357310) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863632) (lf 128657088397396) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510599237781) (lf 5903624713299868942348) (lf 121510599237781) (lf 121510599237781)) (lf 2056419)) (node (node (lf 121506572181645) (lf 136355146301546) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228210715) (lf 1130488178260787212) (lf 4228210715) (lf 4228210715)) (node (lf 1826911) (lf 8560081965106489327636) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 810742502000967812) (lf 126455112319016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561924366530) (lf 1130500274499485732) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 7969759141945038684196) (lf 61029808136231) (lf 61029808136231)) (lf 3309881))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 8855446060660679245876) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7969669054559328321544) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 8191327257303536304202) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 6493929530858903093260) (lf 119311441748167) (lf 119311441748167)) (lf 974903)) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 8191093041535610290198) (lf 14967029966) (lf 14967029966)) (lf 3326223)) (node (node (lf 126456052383911) (lf 7896017206044386557996) (lf 126456052383911) (lf 126456052383911)) (node (lf 127008023109831) (lf 1130500274902138922) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 7453277330577507614758) (lf 135805726941383) (lf 135805726941383)) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 126455380754476) (lf 7046832169) (lf 7046832169)) (node (lf 128656552321218) (lf 1130522266477199422) (lf 128656552321218) (lf 128656552321218)) (node (lf 66528037642281) (lf 8560289140584953397286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8634112154473037873206) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 7674593206973476683784) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192107217)) (node (node (lf 117659959222418) (lf 1753174) (lf 117659959222418) (lf 117659959222418)) (node (lf 135802505322663) (lf 9150621011627589025888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8560262104693537964044) (lf 1777753) (lf 1777753)) (lf 3113020)) (node (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 106115624206496) (lf 1130517865746268182) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013430876934635680) (lf 8191093043734633545754) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957384) (lf 8855473077860397006892) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323589) (lf 1130531063778312272) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630363545429098570) (lf 7674737344151785357360) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (node (lf 97318390276241) (lf 9150620994035402981440) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933972254741) (lf 8191246156226359771144) (lf 48933972254741) (lf 48933972254741)) (lf 974899)) (node (node (lf 18143888187405) (lf 126458199326806) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705077) (lf 1130507969201946632) (lf 8120705077) (lf 8120705077)) (node (lf 6375956507) (lf 6272631656766815633428) (lf 6375956507) (lf 6375956507)) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 8855211866882985787432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1130493677161185312) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648525766692) (lf 7969849211738563002400) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3211569))) (node (node (node (lf 9664798852) (lf 3482023) (lf 9664798852) (lf 9664798852)) (node (lf 15704875170) (lf 8486421107193269551156) (lf 15704875170) (lf 15704875170)) (node (lf 7449731147) (lf 7231754255613330292744) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 8781587032269226901566) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 128657222615126) (lf 434227) (lf 434227)) (node (lf 9003002018649834406036) (lf 6493920523659648335884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859763)) (node (node (lf 990878240020267148) (lf 7527028272577902870556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1414164371881672730) (lf 1130496974353940492) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 53332690001999) (lf 8560172037099036901396) (lf 53332690001999) (lf 53332690001999)) (lf 3293449)) (node (node (lf 10846928735012546469922) (lf 8265060171711282511912) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 954875284410613892) (lf 1130517866685792292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777123) (lf 8560081973902582349860) (lf 131407277777123) (lf 131407277777123)) (lf 3408193))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 9150620987438333214772) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 8191047997842755108872) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994831) (lf 8781695128555888640080) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087519248530) (lf 123157516910646) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134152566751396) (lf 8486466160781729382484) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 7010456379322219577356) (lf 135804250415303) (lf 135804250415303)) (lf 16712130743)) (node (node (lf 10625756950164884652048) (lf 8855247889082935050268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 516151) (lf 1130512368053829652) (lf 516151) (lf 516151)) (node (lf 53332689952801) (lf 8560036930209727168534) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)) (node (node (lf 2751782949) (lf 9150395803058917769260) (lf 2751782949) (lf 2751782949)) (node (lf 126458200178887) (lf 1130514568553513002) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266394310) (lf 7453340380972290916390) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 8265060173910305767468) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 1130525565414785092) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915945) (lf 8781505956480817807402) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 9150666024534118629430) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 8781397851398063046664) (lf 5839167571) (lf 5839167571)) (lf 132507191877809)) (node (node (lf 253979) (lf 1966192) (lf 253979) (lf 253979)) (node (lf 1107989974220161190) (lf 9150639029324633423974) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 8191029990041315360788) (lf 66526963769429) (lf 66526963769429)) (lf 1941725)) (node (node (lf 11476983971) (lf 8634112140179386712092) (lf 11476983971) (lf 11476983971)) (node (lf 12953452704) (lf 1130493676758532122) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 7453232287984164061210) (lf 7181492323) (lf 7181492323)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 9150666019036560490540) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 1130531064315183192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962059) (lf 8191327243009885143088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 128654135607336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 8191291192222633558024) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1666396739890462770)) (node (node (lf 10478020865789331144716) (lf 126458870415456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11511308769138041061416) (lf 1130517864806744072) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 190221015138330) (lf 7674584206371291693076) (lf 190221015138330) (lf 190221015138330)) (lf 3285391)) (node (node (lf 99517413531813) (lf 8264952085320225423400) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1130507970812559392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273482311) (lf 8191291205416773091360) (lf 57731273482311) (lf 57731273482311)) (lf 3326257))) (node (node (node (lf 92368641532036) (lf 3424627) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8559919828922833928200) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 8781695118660283990078) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 112162266251316) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 7453151215494289850380) (lf 1761367) (lf 1761367)) (lf 2007253)) (node (node (lf 4228128799) (lf 6641602571436743295004) (lf 4228128799) (lf 4228128799)) (node (lf 499757) (lf 1130514566540247052) (lf 499757) (lf 499757)) (node (lf 778327) (lf 7674755343157132083220) (lf 778327) (lf 778327)) (lf 3244301)) (node (node (lf 10847144912193109418018) (lf 8855446054063609479208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1468220762757849154) (lf 1130500274633703462) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 131407277777095) (lf 8560226089090658467876) (lf 131407277777095) (lf 131407277777095)) (lf 3162439))) (node (node (node (lf 918828892453732493) (lf 3473789) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 7527136373262611120182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 8560009900915381501960) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131957436268750) (lf 8781695136252470034526) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8634112170965712289876) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 7969732107153134878732) (lf 122609976631447) (lf 122609976631447)) (lf 1117028512710705334)) (node (node (lf 123705863938193) (lf 8633895967397272535068) (lf 123705863938193) (lf 123705863938193)) (node (lf 1573055) (lf 1130522263658627092) (lf 1573055) (lf 1573055)) (node (lf 1585320401054597152) (lf 7453340372176197894166) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293463)) (node (node (lf 26940786663433) (lf 8855256905078282829868) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181279307) (lf 1130534359763107882) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 7674728331454972461094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p45544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e347b28f549f0b3e143b64f8d9eee2ffc1c18fa1062a2fb4148819505fe2f247b88f8d012a0dfc1c2839f02ea02d43c48b470e6a080c3cd81d69f1b3ddc5ff83831f420c545f6829117923dc47c68fa986fe024c1c284491f4f05d47d2c08f1f473da43c44f8d9792026404f8f8c9f430e0c17f8bc91ee21b4c3638b9b06460dfc1c2839f1e9a040c3bb87350f123d940ba80950132027c5b38b4704463e7e01880589ecb04b40938bb51eca04c40578b669f3b1d3c0244f9b8196043a7ccc73d0ea601427cbc1d71f2b1df442487a09f2702841a0c1030092093e3bb88730e9d07461bf8385049e07cc0e88f7717fe1c541b78f9303922f6c0d8820f042208244fa8b47188e303412280b5072a0e0c04982cd17920bfc22486a71872029c04787650e6a1e243e4817b068215e47a84f93849e07cc36986c105ee0be401f81cb032e2fb40fe8203168e3b0c606424f9eee093c5ff4f91910e216a7c7c0a51ed9093e1bf824f1f2231141c288ab07060bfc18a8bed032a0a440eb879b0f3e1cd439e87b50ed23e4c6068f8f05513e4e0e882c1072a2f24049844908c6023c0538c389f230dfc12781d11ec20e0c17f831517da065414881d70f3e1cf43b4808f012a3e3c1ca8bc9014e30e47b78093176a117c29b8c329f1f0254606809b01423e365b38b471f1700c402b4f87885e10527bfc0a91871093e127837e9e9b03040638f4c94433ac461c424f870a3dfc6228b9b1156074438a86d30d8e0e0c17f832303c2093c5ff8f87176a031c0818f8b074228847738c329f171de439c87370eee1cd43ad80c71f160074006819317b600fc01d821f17062d9c5a38097026a01927c5c3850eee1de439a87390f921cdc7c681cf067a3e2c5ed81ad00193e361c282e706793e2e0e7833d036a2f6a510cbb50e2a100c1d383fd1856288408e846d12ce3e2678c80929f0f1b4c360812b001e03040668b8305f2073c0818bdb0eee0bbc39a87c906793dfe5cd81d10da61b042af8f7f0a6e2ed40958f77001e005406080cd17fe2e0c1c182ff02160be43bb81cf0e6a2f6c3ca819305de00b40db4f8583ae3e0e3a187a29f030d6c38b4f7f8aa6157c2a7871b0e2a1b443638c331e063ddc28a8bff145628b42ce8637107a1d3443b8f7f176a049c09580170832117c1bf81810b253dfe1a487169efb3d84200872f0c6e3dee444883f90f620fa7bcc7a3011e1d0c3b64f778e2a094a3baceb1188907463ba811f176907260e4801103a11dd67b88bc90106049c0958143025a0514007801501822e0c5b3802700ca1d743af87390e7a1edc3ba8f7703e6072c5ed81b101c53dde7b88bc90112020c1bf8385072a0aa46064f7182b605747b84f7581123dce0ca81d69ee32e6c5da8f6f81a604aa7b6c2a91ed7023c3da8f6990e61d927b3c71501520aa43da87350eca023c225844d1ebd3d96096812f02622e0c5b38f63807201e27b0c71508b211547afcc2b1e0630ca7aec19703d13d6e36386c10e193d660cb81ea90ab1a443a4c74910a93d5e05a8f55873e0dfa7a9c03700b13d46372872b1d1b3a343844f4f806e3aca7a6c12b17693d2e05580589e9302cc02a4f478da61b1c1914f458e321c5416186ab0d621194341470f8dbe14943874f438342068c36d4f198a963c623a5c74b10e13d0636f8720827b047409e4f3f8dca1cb279ec7090e8e21a23e0c87b0f813cde3708f369e771d3479cc8770e2d3cde16e82f89e6b1bdc79648798afa20743a3c74710f21c5a799c19b00353cbe36e84a90a4a3cba798c6ef0e593cbe07784d69e5b1b74387485f90be1afa402c86d10093cae06c86da9e53118c3538f27812602ec1cf4f258dba186c379870c9023221c4084f2381720b22790c1810b2d1f0e43687c29e3f0b1c0494f1d802a005c2d54f1b8a9601b40bf81549e3305f403681549e2f1b3c3618ea49e2b0f2400687db10e61cca789c7290d1e126e4428887109d124e249809109350f46007801707a13c460cc82509e1f141427e80dc9e1b15040c34f0b845a016a784c543030d3c1e17a80cf01e53c161da85129e07119c1da84189e031b8417b4eff9dfe18143088af29dff2bd43038af09dfb03cc00a81cc9df70ab477cc79b10e61ed277bc091030d3bd63f28ef390921df2778c3f30bb2178c36d4eef8b763bb638b882910da21f20cdc19b033a1b6a775c46707e13ba638a8b431dcf11a420c4ee58dea15a2771c0bb00ad3b8605981849dbf1aa476ec47101253b6e2a184429db31b2436a850e9daf1bcc3884ed588961202769c0b3030d3b4605980569d9f3ac475c4ecd819603d2765c543088d3b2632d87208e271b743894ec788c61262762c62d0c4e1bcc3874ec3816a08a402c4ec1845a016275fc3df08fa3af63ef8ebb90e61fda289c4670821143628986cb0a19162e2c587209d732cf429b8b429d530ebc7544eb788c23ad61d683f29d6702dc02c4eb18b0a3abe231856a9d5b11841f94eab816e015a754c42b08be1042753c46107e13a962a587209d470ffc750c53b0e2e204474fc88710ed3a760cf824c9d3721a4413c87b104d3a661348e978e2e1ec442b887e9d2b196c749c5430e413a461ff853e9d1f17cc7424e8d90ce3a2e44388849d13036c0924e87895612b400d4e85833e07c2741c551094a14ea553caa50a3a2a9a740c2a304d1) (q (ReplayFast.packedGroup 6 0x21147fd8eb108da11a4356811f0e2a2ebc5d68bab0d1618cc4f2866f044217045d94ffb9ff62ec40b58b849ff7058c0b38b989fe7112417f87151fe62e945c780c71ff63c0c2368c051fff14dc6044ffb98063fec10f8221166a302c2e081030eee1df439a873f0e9e1f940278ffd800a0f827fdc19702061ddc39a87c9067a0b9c0e64ff388923fcc7f54ff9985a2ebc29b8c349fe702847fc821f1fe53fe605080591fe72cac7f28fef88be3b3a7f5c28f1ed93f9605480a1167d3e4e0cb803b0da61b047b182f9039d3df6062802f0e321b4c36082811efa0dfc1c1838505fe0c5417b8f4d073e024c0a28fb71ec63e4c7f28fef05de1b4c36880dd16e62da45b5828f02c63faa7f7c715134a27d40f2866913e53fae22480c71eda02a40508fed0da21b3c5938b7b0062117c230807d003610e41df4fe59fe63faa7c9c71905020e7c7b183851ff23fc47c986ad090e01f47f78b89173e031c7f24fef84b62e8c5c68fef16e13fe67f98ff504b63fde5d28163171d3fd65d1816317193fce5c48163173d3e4e38c8281073e3d8c36986c105ee0e147f88f931fd53fc65d28bcf171e2dcc7f7c0c71fd93d8e0a48f629fdb0bbc19e81031fae1f227c9c25b17462e340638fed00f200740188f9316653fb638a814916e20bbc474866311d53fae224871905021b4c3688bcf17122e7c5e680c71fca01f403c841b0292037400d83a1080e040c5ea87790c663fa639c8fe78fda10127f2c01d00623e4c5974fd790e61dda7dbcfd700623eda7f1c20917493f86011809f1fbf01247eec08f1ed33da43a74fdb89d2042a7ecc66b011d3df60088f7d1faf07cc7a680551f6f3ed45e78215165d3ed6104820f16693df67be81e107053df60088719018a0a0401786d30d820e0c0f382f7136631041208bcd1e9a01e41bf839f02922dc47b8c2ef11593d360568f5498831c544e849b38e2a26d433489b2818b1c54610402f8e321c540628fb71dc600bc1408c21833e095a017c3831fae3b8c7d58bc91ee23edc5ed82ff062a2e6c7a681030eee1cd43a7802f04462d1c01180fb813e0122017c0c504b23ed47db8bdb04e22ffc0c98ee31fae0bfc18a8b9b1f562f247b88f4d02061ddc39a879518821de439c873701f630e40178c2100463acc5a34c218e2a00341d0841718660e941e98c209883007401c81b705de2e0a017c193087210bc6108c33005e0e9400640fb81f628861c2837e81f73b8c7d58bc91ee20c545cd82ff1e9a040c3bb87350f12029c7ec8bb51f6a0dbc5108fb7018a09c45ff8fd71efa308401e877d0e7e1f9436986c105ee05ec0ba85710af215dc096812f188231145c184d10ad615a4236846901f6112426f8c2b186600541d381eb0b7a0f9a7ecc12706fe04b41c281749efb2f6c7cf802f1792029c7b88715168e01243a789d10e6a09142ce87651efa023a7ebcfb717b63ed451081f3041e3e7c5a34ee39f6e2f6c5f681f71f6e2f6c5f68191018a0964771808301123dc45e48fab181a0e0c1bf8fd585fe0e147dd4fcf9df20aa2771cfb717b62fb40c88fb5144203147718c0d04e22ffc1488fcf07060bfc0eb879f10ca1da40498449011d3f3e0628fb51dc630347d58bc9013e029c5a38c3900623f3a7e9c2b500b13f3e1bf82b51d653b8e7db8bdb17da064406282590e321c5414e828104ae00447e78fcb014a02a40508bc918723b8c5a34fd18a1604427e7ca211f9b11240494fcb8516023c7b68769070a1cf41be879f05fe075a7e4cf73070a3f1e17f837c9f8b07cc0f48f6785fe040a3bacf671eda30e47b087749f83058c0814fb786fe3ed47db8bc9028a2ed41c182ff018a09dc6068fc1168e028413a8bff0512288412c8385042a3f14049873508921e6c7b68f7302c62fb418a8b9a828b05140934fc5842a02843a787b505520e140c2814917063f0e01080489f833ed401d8a2100ad3efe10f80589f7b0e441544fbb85523be40eb4fb990e61e6a7dbc16f1f6a031413b8f549f6b031438c8fb5050a03147d98fab17922d9c12c837f070a3edc0968131024e2ed27dbc0991ee205d43c587390eba019400e801f1d862d1a7dac0c51f661c541378257002200540cf8bed06fe04ac5ed80c51f663eac36986c1056a0bdc0fb8b6717921c6c5da81550262255417780f317053ece38c87151efd288606287190e2a0dfc15d8a211eff0a0c7b2c2871d7f066412b4a21818a0dfc15d81d1815a0e7a062cf7717fe07447b28fab181a097c5b380ad1eee2ffc7b28fab181a074412f8b6704b62f6c01d8079028a2ed40e88f7717fe3d947d58c0d04be2d9c12d8bdb007601e40a48b8300fa0a240628f7f1d7e2e6c0b18fa102061dec39e8769011e10cc7b08c33188a112c5104ebf9efe07447bb8bff1eca3eac606825f16ce096c5ed803b00f201f420d8289086630cc29b8c451d6230e475f84df1f6614146154fb388960e9c1ef87df0e6a1d3c3fb847f05421a340288c471d822d1a75fc56903020dfa219c41b0e2a3c0c219842f1856308461c844d07463ebc62284690ad615bc2b884df1d7d3ec643987de9f5f11340b3808f0eca1da439a873d0fee1f8c23e855107bd3dfe7b28fab181a3dfc61980a918723ac47d6c53718893eae1ca837e9eff0dfc7b283950126303422f8f7e9f430bfc1c14f8d8e6a1e240bb4f659792) (ReplayFast.packedGroup 6 0x2f9c6128a3708b61e8c3a187e707c20f941d384df185a3fd6234856e9f6b063c12b4a37832a07624a4c9491f6a02547fa8f8b146d40e61d383e096cb173c1d383e6946f3dbc5d28b35013e028c5de8c071d6230245b28a371f0f1c547c34ff59f6a020c4a4802f0e7e2f7c14c81f3171e3fd45f7819520722cd404f8bbd028a0c145d281d7018e3e4c3d0503992923ed404a8f8aa06f1b4c3638323073e0df281ac3a709d20f9a7dac73f17be00bc4a48ff517de06547da829903e61b4c363838305fe0c8c0eb8f6f0f3e2e94819c73d20631da4802c11f011d3fd638a825304ea095c0088f4d00ae08c27f8c01504ad3fae0a28bbc9e8f14142b7494992920e0a516c03700ad252639f802f1292301c5ef8fb31eee2fbc0ca829903e60bfc0eb879f0e7a1da45ac8fb50da61b1c516808f01322ef47a383229f6b1c5422b845b1eab30147818c029e8f3dbc5d28eb1017630240498b6588be28de29b8c04945b3d1c7b78ba502ce056c6048eb1177925265ef8fb31eee2fbc0ca829903e60bfc0eb879f0e7a1da45ac809d08a2023c7a38f6f174a059c60484510f461d0c3f3879d0e721fb44a4846908da30146018633083e0e9c202494988a215bc26f85051806248e2e783e48e7f00bc38d87190e2a1cfc7d98b651fea28b41bf8383062a07941cf894916b22e3c7fb816b024e30240c08eb10ad6301c2348c05088618cc20f892292930e7c1c28083052a07cc4a4825f05521ed43db87350e721e9c3ae8a371d6202ec7fd8093024e050c22f812d00ca000c01382490c662de251bc7190d5a25343458689172e30dc0b18221044e2ebc5eb8127025a3ed24a6c715146e19a451d4949873e1c6438a8b4d02d62d8c75886ad16c21a2c4a48669129928b60178ff5052a2d940f9873f1f663d541bf8383070a0bfc18a81e51fe23fac5a68a2d04b62d4c10f8b25204e114422e8b611d622d8a516cb4d052a1c5436886c7200a2d8475880bb16c6024c22f846116be2d7428a863309d228b27f5c3851fd61124228845d012602ec0c1856b18693fc614a81f30e322d647f88eb10d5a301c04e8451011e40c43b38b350e72087c11387a9179e302c13181930d0e09243348a369fe32e3c14a81f3181211748188b35043e3fc45e7812b024e050c0608fed16e540c600f80971fbd3fc60f9821f1fe240be0198ed09fd7097c04d8feaa0533c0c6134ff596ca1cfc7d98f77005e2fbc5ab8ff51eaa026c14781f320520dfc1c1838505fe0c545c68feb204e099c599821f17993fd639f8fb31eee2d5c5f7802f0e361c641bf8383062a3d545c68ff502d6049c5fd81811d6215ac3568bf908d21a2c2218bf7205b107c4924b658e7e3ecc7bb802f0da61b045b28bef16ae0a3c04d8f5506fe0e0c17f8315171a40348148fef1fea04ac09381432042003c00a82f904ce071c5e6502988a211745fc8eb117f5403606080c702562e8a5b2cb651ea93ca65d58f0317592d96806802f052a1cfc7d987190e2a0dfc1c182ff062a3ca45a68b6504b62d4c81486ad16c21a2c8158b25042a09044f2502b8166408a814ceb116c611740b59027164a00d475950278142085404787650ed21cd439e874f0ef640260248fe38002040a5b2c385052a3f8c8028b610176402410a8b651649402638a89b5012618cc22f8b5e96cb085c1048b6516a63b0601a8ec0a00b02a42289008855f0abc0474fe38e3205ac5b18eb10d5a2d8434588d49e530e1414a87190e2a097c04d8fe3204a26d480286630ac626dc5cc86ab1e521ab2812d001041202cc5c49023806a0162802c715136a19ac7b64fe38136097c1c282951fc604640b19023042a401405d80b32017402c2288b3ea00b026c14a8093018e058c2248fee9fc7026c8109023042a3f8c5958b9f016600d48025023870a1c6438a89b50cc619ac4db8feb0d561ab47948ffaa0430e1436986c10256049c0a1800f002a04b40be82f900aa071c7da8b2f042a22aa7dac09b00523ed480dc06505521d7480cc8750f6d403601782950e7e3ecc36986c116b23d541bf838305fe0c545c7900d1812406c22e826320322f3c5d281970256049c0a1800f05f2071a806cb8f052a1c6475886ad180e0274228900d174a3fdc80fc0c71fdd403636986c10256049c0a1800f002a05f417c8055038e2cd45e7820f2019406e5c782950da61b04604845d20322e9409581270286003c00a817d05f201540e38b35179e083c455501982d6031c80c901aa03b00cc02a501b82d6040a80cc77b0e7a1da40478537012a02746028c07202f117c04949ff8e2a27fc1208a9aa02b400c0474fef9fde023a809c8650ef52ad638a8ab90cd22ad2808c0a507223db2807c3911781403638a88bf0cc62302801c77b1fe721943b44fef8ed63e4e77981029efb085410b8b448e7f3d347be819700760314017837f0706024c1c2839f05fe0c5422481451f2609647f981f303d616f480190051fde2fbc5c78295018e40342f3805918062cd4081877b0efa1cf439f87690fca023c0518c0707c2117c1d38c04a01b07cc605821b00b22cd27f7c1f300b208542248fef20170a3c7f28b3f2013023c34582af8eda0abc803c7430f7940160f98ba5042a0164595500383e63fdc02c900102c608545955001842a2ca27f9c4490e323fcc04180891fea3fdc15487b50e6a))) (q (ReplayFast.packedGroup 6 0xdf41c282ab05521a2c04d8c251f0e2d72840c669005d41d601785cf0b8630a44a4828f03e6096c12f8bd316ba08b47c38c251fca11443459081023e1cd404787b50ed20ac439e83850f3e0df4839c2ff1ee52c4638a8ba1175a173c7818baa8e8b41047b782470b7a25240f9873f005e1c6c38c871508ae18cc83a8ba10b86173c5d98bab129a2ec4839825904b6097c5cf8b4f045a00ec59580a10cca1d14356855f0aa62c4458c84f90b1d1d1605884611d6e0fcc03e8ba90742106c01284050fde01343a28758a0e706548395075805e4104123873f06de41d429b8be9129a2f8c2e5834920fd42168338ed2a1071d943d382490326047c5e5808f045a02845985075805e4104123894906de173429b907504ba41fa74fc6bf0e2e3a7c42d50818eca401283fd07b0e5941f679f907b8e2e3a7c44250799d16209283bcc25129a30d2767cecf165941d60ca863320e70a3c0f982490f4e1ea439a87390f6a1e747b982ff06fa0e1433282aaa0d316d47c8c6bf1f222092831ceed0b6921f643e8716a0833dbc123802f0e7e1c545ee8ba30b9e2fd4781894d17ee40fe29b8bfa9f170bfc1be83850cca0ac2152c03b00f1091e7b7802f12920a3c0f9873f048e2534152903f17ba2fec5d1845d1f1625345fd81672082023c7b68769070a1cf41be879f20af0bfc0ee4f8b812a028404d8b331f162d5a820c94d17f6059c7b782592082023c04a80a101362ccc5ab904fa0ce41aa820c7690e7a1e7c7d081dca07f1c547f9c253209e3ecc7a3c03120d10a96123894d1ede00bc4a4828f03e61cfc15284390c663f9c5d08f4717d13f9e0ca8a3704921e747e8c8750f513d1e017873f03e6252412382a50a6e10e277dc461012510e64a687151e063dbc5d68be5185e059c0ca845d1f960254050809b167a3e2c5af42a5929a1c547818f6f051e07cc12c825b04be3bec34582a508722eb45f28c2f02ce28dc22e8f78983f3fcc3cf443983e6115c3198439183e1cf43cf8f469f0306041cf4c1f8ed2158c047443996c62f645f48c35007602c403e8a37083610e43ce8c1f0e720e947f34efb929a3dbc14781f31df6115c319866f108e1cf43cf8f81146e2fa27c0c1f31e8f28dc29b8ba09df7253438a8f03051e2f946178a3708ba1e7c39e8847048219ba4a6c46d1e8d091e39f86cf0d8e180482b824704821c54571474d9d620e7a123cfd120ae1cfc36386cf0c023dbc0178949051e07cc38c82471742065451b879b0f3a1cd439c87b50f5209243198bad1f0e1ab45d780a90d164102123c71920ae091c7e8873f0d8e1b3c300802f12920a3c0f9874d0d5a25343458be7032a28dc3ce87390f52198c124494d9ede0a3c38a89a1163a01ac833866b1fca40f23a6d057048e3f4439f86c70d9e18047b7802f12920a3c0f9836f01623e1c82f874d1df62f940ca8a370f3a1ce43d482490cc62684833894c9df71c543198ae28e9b1c6411d8281051e07cc38a86850d561884116894d0c662c7c3378537108a3cfc39a88850f6a1d3415588771f0125365f28b3d146e028477d42479fa2415c39f86c70d9e18047b7894903e600bc38c8715146a253412386330cd61ab40588f8717ca2eb408f811d1f96259405280a120ce3b3c5e14fd1a0ae1cfc36386cf0c023dbc0178949051e07cc7d98fd1207e41cc12f809b20c541ce5aa8b4f16a228dc052815b1ef140fe38a844908a2117422d905f16ba3094613841504be15ac245894c9fa325240178fd1207e114422e845b184a3ac46134fd19ede1b4436380950152028404d8b61164a3ac483380571da6003c2c68fd0a07f3ecc82b873f0d8e1b3c3008f6f129207cc0179073207d253638a8a350cc62532839cf6f051e3ac4839825f142d41ce5aa8b4f16c6415682a8a36a0c70a3c38a8a350cc640f282bc73f005e252414781f320c6413c5ee8bf51666116c050905720c22d5a838c15b0262023c033906f8eca21cc3ad5057a0c6415a836c03d00f9413e38a8253209e3eca831c71520c6094c12b8fb3002241a60558056a0c71cfc36386cf0c023dbc0178949051e07cc38c8bdd1746418c05b906720d22684355822d05022f340c881d90f361cd43da906b16ae026c13382aca0d700c403c50698e2a0474331899e934304744d0506780ae419638d80310066055a831c02f0e7e1b1c367860112921c643568bf90d162b92830c01f1ffa01340ec874f00161cd43ef83e09f0f117c7c3505f88ae116c611505d8fd2416e04787450edd3ff63cd87a30e6a1d0c3a787e71ff9415e39f904f1ede00bc4a4828f03e62f745fa8b3308b6028482680b120ad4166026800303b1415e7b78ba30706024c17f846303ba2fec82ac79f02ce414e39e90518ed2023a827c71504a609d4118504d9fca0a3c5d18bf51666116c08f904b811e1d943b487350e7a1d3c3f18ffd9ffa0132824c08f07c21da4823c8650fc540f67b7837f07060e1417f82b10f6a1cd43b2879b011e077481e504584ea094a821c7a310361f9a81fc6c70d9e180414787190d5a40ec81f8a370f361e7c39a873d0f6a1da4820868b184a2ebc61a845b02ce023a820c715163a0904156503f851e1c545f38ba117d211443458167163a023c120876d200e0ab281dc28f0e2a40ec228868b163a090415687b50e6a1d943cd808f146e40f608f8ba0a077) (q (ReplayFast.packedGroup 6 0xb0c30889fe86af096436086d30d8e1c545cf825b04c62e945a782f706ae0c7c0f282250e1a2ecc0d98a730c0e29e21abc7151502290c1cd82ef13662daa16dc301174108f61bb836f1ede1b4c3638715064223ea071c35f06aa0d5c16d82d905ae08f40714f3b93660e7a071c0e31e762cac7a38b4f04c6097c5cf822917493b3e12d8b9e8ee7098c12f8bd104523002071cecf174e1dcc5df814516b6025c0714773813e038e7ab80490e9e1d4443988750f361dcc7b98be101c62d6c131825f17a2087460040e39e8a2dd4071812d024d3d5e00f802116b62dd47a2c0cd028e04a2767cf3b06fe0e147678395173a027c19e87cf0f9a206c42487570f4201247b98023174208745cf4ecf84b22e9412f8b4f0d821b4c38a839f13663b3a79dc6c10da61c548578ecf85f223a24dcc665005d26de7b786d30d8e1c5414e824707060dfc19181e5073e19ec0a28f4504423fca4dac2d906ee0d524d9c0ad1ec5269e79d87d0910b1c54232869b0cfd158644388851e7d0d467bb829d0d821b4c36786c70e321c543a98351005e1cfc1478f57136a26cc84e86630cd617e430089b9136e3c0c37286ad0b3a158476789ad215e3dbc19189a7065a0be44d24ecf823e2fac05080a51d9d26b65d186331759158638d86c10da61b442b08ec100b20bdc0198037134a136c1ae82d7135a128474f4f57853a0d4439f875303fa082410a8bcb166200d402c856181663d5a1a8c75306a215840fe8209042a2f2c5988fb7806a016a7bec1fd17c93ae60fe8ba098873ae45954a2b83fa2fa22b0cf770d8e1b4c1c1835106463dbc3cc829d06fe0e7c1c287530e2a28ac341867f012616f4342809502fa060c81e89530ad6158408e8bb094571124235846508e226ac7b680a91ff126ae08f856317610d461bf83830ea63ddc1b78715062a0d4433d868303d61a14224846508e200540cb812b1ff626ac14e837f070a3edc1048bcd16a62f5c144809d055d0d4614e839f0cbe1b0436385f30bc21c344d78351204a0a744d78c431efa1b4436385150d821c3432f902108ca28ac2af8a2e9457310c10b871b185230dc7a884e90a2e15cc2c78a2aa04302cc049435193721b94395888910f6204c42e8350935f1c6438a8eb108e21ac433f43518e2a26d414e839f0d8e1b4428a89af0abe2fec1448351176205148108b6286a3129408e835112a61afc0c086351d0626c2860c0c72119310e10b8c428ea70e0c7bb82ab053a091c36986c70e2a0bfc191837f070a0e7c3a9846f0d06177c11b8233217f02cc85cc03500ad1d4e7b787990ea602a485c846b08ca11c47fc50b98d9e1b1c38a86830cfe18742fe479985120a2c5ee47539ede07cc36786c705521ee443287990f3e1d4c85c8f73174242fc2fe80b303e608b45e5819300ae40bc00e8b6f05de06da85fc7150d0642b423890bea17307cc5ee8bf503ba075c2e2819117fa08b45e6475383e60aa43dc88650f3e1d4c85c8f7303ae2ccc001804ca1730aa43de881b0ffa1c545d08be321721a1433f844908e23db485fc16717d142e685c8be7217b02ec85dc465012542e62268beb0906059c2b88be9201b11c42b542ab853a091c0f9871506fe0e141c182ff03ca0c5433d86830d0a3d1434d846f08e208841138fe505560acc3dc88650e761dec8068289217140365fd8bf5201a3f6e0b58fdaa1731c54341847108de11ac8568ffb02d604ac6138b4317b230bc0608193004642de1d3800c85573f945c6828905561ee45c48b2910ca008c3a9804ca16b00cc02d50b384162f2a858c0ab20d542be066812a96a32d448578b4b025e2d3a857c13702622daa5a8cb6d173a04d45a850ad8e2a19ec341868508920aba84ccbc302ba2e52820d041170a056c5c34f939776056c0ae8ba31ede2e32336cf930ed61e84047866d03bd1e9e43987a69fe742647f98b569f1718b42fc4f0b806a3c2a39ec71517ee3c0c5fa4735851e023c3b4873d0f3e1d9439a87b51f1628da855c71504a6095c12c818f1f9542a60ca85cf03bd429e7b981dd0b9e2fd2852c08f183e3dca851c8650f3d42860818b8ca13f028404d8b24a13b1c5436786c7136626d42fc861b0cc626da84dc1f503fe2cba84cc26704be2f3284bc78d212b21943a9509383fe3f0a848c63317c9423e38a845708b62f947818be2a11b023c801810a8e871e8c3a187e707c1422e054808ea113221c3e850878b86173c6145083860a2a5a7e4c0a501422cb23d4c7151566199455a4739832a09243d387a90e6a1ce43da879d1f920aa2840c19103b141060ae8163173940663d4901905593fce12d8b5295371c5454d8665152d091e123873f12931b4c363874586460e0a123c73f0e2a3fcc123443997ca173c6114247848e3dbc017873f20821d14588843917ca19a44a4507590ea1d725f5cf6b0559252639f8949210200bc38a8f0317c617045f5866520e94206054809b17ce3e1c5aa5075805e1cfc38a8f0317c6116c4a4828f03e641d415687b50e6a420a83ac7150e32097c5aa8f870d5a2ba221cc02f0e7e3dbc1238745162241044a4828f03e61c542e190751e06253421c8c31185e096c22e816717aa08b459e80a1011e1d943b487350e7a1ed43cf8f8b9f163dca83ac02f0b9e06544a4828f03e6308c83a908104921e9c3d487350e721ed43ce8f7305fe) (ReplayFast.packedGroup 6 0x2e528bccc450a6e3d7a8bbcb9b08ae2e528bad17505260a546089109183945d60628bf117ea4424882517390ca1cea8b8c73d08ae2ffa8b4d10522d13d7e38a8f5ea2df1c546088c191e0614dc609516da07e1cf28b5c001009545a65f882951839459e2748104a2cb45545ff5163883610528b0c03d00f1457e5dd812f16e1457620d847ca2b70ebc20c51599ed226b45da51578e4e30ca8aac72717f544161499104a2a707cc0f5515189be031c082514f8aee43828a6c45909d2041477a83e4a2131c54884514b8606040a8a4c7271811451e10c904aa28b13a4846505fa0be30ac2298c32a2870c840f451418eca023a89fcf87182544f63de805110361d5a89dd10b051a2fc289cc08f17d61d9443987b522062fc412d8bd0a26f063c8955135832a44aa794c71508aa11647944c0b9816177c6015133826215dc4ac5131a2620a6414d8be0a2632fb414b8c1ca05340a4617512f8e4e2fc2896c3091d3d44ae7bc81d8a253219484e51278896023a43dc1dd1df20ac242ec87b10ba1afa892c9491831448e05090f88ec301943b087a2a2431a9c168511f83f2008c024511d8416008c1548049223742543dc4fdd9fba014288cc3ad07e1445e26f85710ad144560119113841e0122888c09f03fe0a2c87c510f8b7a1a0a886cbff21b62f6a885c29305123002884c5f30d052dbe00f802116aa3d145b75107804a012a882c29b17fd440e1c782b0a2030c0c60950ff89d20f7a87ec5bd07c143ee2bb8482a1f3402440d87a303ae001c0018340a0131d5c3bf90089ec311747b050f7983e077287ac72717fd43ce35382cc9f47023c7d1817aa1e3115404750ef98020c2c5c747ad90361eb2876c69d0cf5439e8738bb4a1b7066486d50eb8fc60f7a874c4f50221439e1a78bfea1cb1f543f442718e2a09c412950e3a0de023a870c08f09063aec3b250df824e410286ecbef069e300286dc71504de095286cd09702e9435e86b878e9ec71b3c36387151ec5435604b90d4a1af012c4248754a1ab019402590d3a12a1d7a868c0c70205433633a86cf0d8e1c6486650cf825603340ac50cd8bee118435450cb8e321c54864c25705091f4e43d87d2a18f027c0ae817502064316809878ca18702d402c509d8fc60f8282dc4df0ad22ec23b1c7ff0faa1d8a3b0c81b0ec140f62f383f6854b02bc13b82a4a04b3eac5d24ff9a0b61ffa7dac8e9125e03844524f698e2a2472771c16f07351d0640d87409883023c7b4804a9613003c0188159025123ee1b7839a85570aac38a837711f52a7634f867e8e971d2c40442ab8e2a23ec36086d307062e9c54e82aa838f3eac36086d3215e04ac0a282f9002a003c7d981c685570aac38a832b11d129ce444881390f6204a435c86d10d528f63b6808e91a72e9c7b78b9090073eac7d947b7970a42bc5b4475390f6200a155cc4101c7038c3d482ab0ea63dbc4698b910f6e2efc0ae8c010e361c540958127002a005c066815913ea2fc451e8c1d14e6112422b8419182529ce1449010947b2efc5c8871b0d8e1c5436889fd08ca11c42378c151832164c60885150aee13a458449fd8e321c54049867f0d0602c430e86b093eb1c5412b47b791a61edc7b787150256051400a80cd04ae1b0436986c70e321c541418a0906420be44fe832913e91ede6008715070a0e740958127028a0054066812d16b62dd404d802700ca1d7443a87b705520a2451ac25717e1234e7b788d30da61b1c19049ff870a2a024dcc71506e228223a9c2ab0f52038c4dc8753174126e65d38715018a26e40f289ff06e20e6450449ff974a2e9c36086c70e321c54140822107321c345d9838b14e62aca4dccba711a70e6454047538f520aac0e9839905562e9c36986c7063e2a0239cc7151ee6075c7da8ba285570dfc3d480e311a62e941558ba105161d4c7d982470e2a0e147a6838301260bfc2328baf01521ce41548ba30f72095c432818f0f3e075a155c0c50555234e38c871502560dfc00a839f04ae051414188d28f53038c36986c70e2a1ea44ff8f6f07060dfc19182b50586079451d867b137228d24ffc0e30f521c544ff8ff906f927fe07187a90d821b1c38a89ff056a0b0c7bb8a3b17463b8c11281e50e1a2ecc51a860b14793b8e38a8ba105223f9c2de86650cf63b8a4ffc0e306fe1ea64ff8ba706e227fc5d39025056a2a0415c86d30d8e1ea40f2831e8f531c5433d87a9176940964ff8ba70da61b1c38a837106ee28244fe82c314760c7c11281e51766181451a4a8186ee1c541b88a8093ff3dbc38a89ff1ff30ad446949ff8da61b1c19087151ff20ae44fe8a0906e227fc5c84ff98da61b1c19086c10e2a3fe45408ab906ee2e441828be1044a1c3460d861115753fe61b886d30d8e0c845c889ff0e2a23ea4ffc6c10da61b1c38a830506520cc45f0821d044a0bdc4ff4f638bf217f4237867e90ef1c6424586ac8fa30ac4342867881c7038c3e8888710ee0d7c38b4a798dda15643964a439826115c60e49ff8e1a29e211ec18f04a9038e1af80e306de08f41ac82d905ae27fc7b786c10da61b1c38a832114862a7685782f893ff096438a835784a62e8a11ec36f047a0ddc1b8835704b21b0436986c70e2a27fc1cc8a81063e07941108ab30e1a2ecc539c607157527fe36086d30d8e1c5410e822b063e1c345d98a81153a)))) (q (q (ReplayFast.packedGroup 6 0x117c4fe516d875e02bc223513388be43d605e809293431c542af855307be11f41d0841b082d10ce1218433134203145f8838306fe1cfc17f8315070a3eac5c68bbb018e414e08e90c69343414c1218433183a455c08c871b0e2a461412982570032066420c845f134244c4147829906fe2f7c5e58be7056a09c47d58b550b2605545dc820f2265268638a82570032105c20d841908be066412982590d8e3c0c36786011ec2059c38c808f0eca21cc3ad87f7235245b413880770d5a154c87a89a109022f9c2e78c24a1eb1c543318665023a267a60ec02f1839414e219871522ae3c0c1218f6102ce2ffc5ee8bf105324614829879f05320e0c17f8203214d3e1e8928f87180d10ce8ab8243230a10cc06290f4a30b0254050809701464614049845f180e09c45b0443384860dbc89891571ec2059c047876510e61d6c3938432a353007c034516d96aa2d745a985cf03f2412a219c71517fe094c12b82590032066420b8bdb083610cc011806916cd3d3604f80a11e9a2f0a8abc2430a6e30cc8d48bf7052a3d840b39157011e027c0508bc3180a3eac8d85157848614dc61991a917ee0a540b3876910ca1dec3cf915722da304a8d4c5372352028404b8c0504e22d7a8d9c1ff0e6946c63938c12a35f17342e38e9ea2db0e0c17f91af22da2f928d7c2031ee546b61808be4a353090c29b8c331ec2059c38a80c504ae2f9400a818f03320a645ea808f03f21da4432879f03ae0bfc087838322f60c2c60951a588d61c548d1c9fd0cfd468622680a30e2a19fc34186850b7a11fc75e83e0a33702ec04951478142114c8a3519583fe0ac477c8f72a323112c81c516d862a43448bd514d8e2a031412b8be903320a5c8c88bd8a24b028404b8b58a16f023c3b28873214b1fdc23f4faf83fe44aa7a6cfab180930c61a78bf693fb1c544fe4bd78e321c541298257012606648d04959889e028c241855107c91ef61ef873b89be0442121c11f023a0484121895917321c5439d8c1907060dfc17f8385218e2f1c8928fab018a30245fd80a1042a0a248049027103611243de89878cfe1a14158495992b2119438a867f130e27f68cd8414930f256423287150d0616f433f869b0d3e465429b8243023e304c6028c3101422524062910917ee308c1448459228d256638c871512b211ac20a871b08320ebc22383a10026006420d919f1e06465429b82430242047c34180930b7a01bc057806d13fa072c7a690a5130e2f5c60a8faf180d42968b78bd318063ebe12d83509e9b1cf48a68b8c92b3465429b82430242047408f917b182630b41c1837f089e0bfc1c290c7178625247d580c5180a2fdc14490268487048408e811f0e2a090c39d8c1907060dfc17f8315070a2fa41018f4d08ca19fc34186850d3e16f44ac8c089e9b080c1c182ff06fe1c6c38c8715186a028c4ab8f4d185d255e61a844b12ae2fec14890a492af30d422583fb02321c6c38c871504a642ac60482711f560ad45b1844302aa107c4ab473b8e321c541a78bfb018a094c8cf825717d230bc0c78199052e2f640fc80230e7630d423291a28e771c54051844b2256023c2de87670d0621d42378737216e309a121c7150a6e4654121916f07060dfc17f8315070a1cec23291ab110a19fc3418f0318621a1434f85bd17ca081c602895981420a2c43d473ba32a090c8b7837f0a6e047c38d87190e2a1cec4ac8f4d88d6105420c80930cfe0ebc1638f4d088d2566616844f23511cee12191950a6e047408f895922da113c8cf8c2c8487465429b8121023a047c38a83db08b246947d7847508ca46ac89f8c13012e007c20a841908360e84033875f0eba219443a873b0ece0034121808ea357119436786c70e2a22141c18683062a17f27d7c11f023a14dc8ca83db08b2469438c8715023e14dc22c91a908d6105438d8419075e111c1d0841b012602bc03689871e9a30524c3c11d1f5e09144c351a9982630b4051838305fe0c545f28291234f06541018f859f0a023a8d2c71512b211948cb8bf7082a19fc8cdc48f0125256638d87190e2a25642358415233e10645f883af088e024c7e5c0af1e99256608c871b0e321c545fb8c13185a0314129837f0146095c5f28259031e080c7e58c0504e20af47d582b502aa110c4ae859312b211e44ab51958a6e047c38c8715069e46548b680c504a6095c0c78199233e308c8cd8461234719fc049869f234302c4143519f8e2a467612b801908d610628cdc715184630b45f28bd508de028c227829703f21a0c2de912aa32b0d3c08f9195217a116429b871b0e321c548c9846b082a10641d78447233302b404951938e2a2fdc61680c50146464a8cac45907b614dc38a919508ea11948cb8bf71776461420a809f003e106c838828d230619fa8cbc4650d9e1b1c38a80c50cfe1a0c34d85fca32b116429b871b0e321c548ca846b082a106420d801907420ebc2238061232e3ebc12b91849f5f028c7d751978e2a0a340498257015e2fba8cac71517862fdc04f80c52327095c5f28199052e2f548c8c08f03f2008c3b4918fa12a01328c6c4df0209462e62284e9173546265b18f871869461e5b38f87187145f68be8c32a27f306460a8b5b0a6e44fa8c2cbfb16ae2fe429b8f8717ed460e5f7869f17f146068b28bf0a2ff1dbc047517d8e4e30ba8bdcb990a6e) (q (ReplayFast.packedGroup 6 0x116c2268bff234a2fe24d5c4690e2a106400c825708d215ac2b8871508320e8420a841b07f61cf484e87df0fc621cc43287f70ed211f40478bf9234a44123cac165048626ac4ff879508b6417c228845722e2253461680c522ee3ac4847830b178644445a98c048f2b27fc14d81650486023c3b2876910e621943fb87e30ef61e540628bf717ae2fd44a6846d17a62e325ebc3a717ae42725edc483222e0f7a5ebc3a7018a118c5fc8bcba3220f7c26f85690ae21994241479593fe0a6c0b2808f0ed221943bd824317b6046c5e58bd70f2a308c4a6846d208a2e523cac24302ca0a6c047876910ca1dec5eb85390f292f5e5f1894d08da2e2c5e9d1510add1e5614d808f0e361c6438a825304ae09640c78199050e1e54236856f0ad6024c5eb84f3015a165a3cac76910ca1e7c3b288730f6a1e5414d8c0317a607fc01181b703b20aa40eb82d506c646ba5e5c29b02ca023c3b488650f3e1f8c1ed83fd17ca10e460281ff03b2077400582ff06160f9c5ca84df02290ff604783fd17962f7a84ec56f09be0f7a5e5c76510e61d3c38a825703322f2c7d7c023041601321fec3a7011e1da443287e30e2a173c8c883e709be15bc2318257180e063c7d7411b811e090c38a90db04e2094c12b8259031e046c5a983fd18452d4e38d846d0ade15ac04984f3017a02e42cb43fd8ece21d439b876510e61d6c5e98b5d00460ff208dc08f0ece21d439b876510e61d6c5a9802320a62f945aa83a70235414e2e781f922552d4e3b388750e6e1d94439875b17aa2d4c1d3801f0237046c0324bdb85360594047876910ca1f8c5fb8bdd17b62fd44a6846d208a2e325edc3a70b9e0f9c8c884df17f2118c2b749ff848626ac1b786d30d8e2ffc61980c517da2f6c82f844b0802253461c832717363ac44ff80c70616414c5e44bdb97fe03145f6836f22620594047876510e61d3c84e8c0d03fe2f6a822c56f018e0c2c26f908c97b71c54026801f00462d9c8228bdaa13b1da4432879f17fe03145f6836f22621c5488681f90322095c0eb801505fe0c2c0878b9a9357059438a84710ad615c44d580c5221219fc5fa91570d0a42743ef87e310e621943fb87690906023c1469182935711c40b289ab225a443c8ab894d227e2f745f78b8d230f07fc8c2c30b21f1455e8ab8c2317ea112c8cb8c24a2af0f6c229844d17ee465c616512d851a0a5c5ef510f935611c40b28715011e1da443287e30f3e42748a6910f22594536238856f09be05944a6913f17ba10cc5c6513f8e321c5433f86830bbe2f5c358512d8e2a2f8c5fa8c0304ae07fc0c781d8a13b11c42b784df213a43461d383dea13b0f6c5fb9197232526ae23889a18ade15ac38d86cf0d8e1c5433f86830d3e1a742fe84f30b2e171e05c80928867031c1c4c30b2119090e38a824308660e247818c27134226ac1a78c19023e311414a845b011e1da4432877b0b8e2fa41c182ff062a43445cc45c7852a116c0ca909d0b9e171c89549ab812e028c8c449a1848610cc622871507123c0c613845b17f626ac4d08c1902ca45324d5d1850711171e0ff8c08871310cc1c4809f0142025c5e38c0916c63eac60c82710b8d0e261218433188a30bc22b8119071230644d08bfb052a26ac5f4838305fe0c547fd901f22f526ae1218433188a26845fd82950232427460481ff13561cd284ecfab07062f1c17f815b234d268638a80c51eee2fa412b838306fe096414c818f03320bfc1c28bd903f2075c3d1879b103621cc3b687b5011e0aa40ad8c091f562f1a1c4c433071203142e3438988660e242e3c34f17f50e262198be90486311422b81650536023c29c89a1181207fc1c4868b0b8e30d27c3c6311d3d1736005912a8b8f30240ff871504ae2f5c0c784612256173c61343898536023c3b488650f3e1d9443987b50e2a0ac45f5838904b209540c7912b03ae17342e3912c93431d9c43a87370eca21cc3ad84330e2a09c4129825716c609640c7801f07fb46a403283fd0237046c00644338486455c2198f87213a268404f8097014644fc8d9873e934310cc12191571f0e427460e82951ec2059c38a808f0eca1da443988650eb61fdc3f191870e7e30048b789a1182a46d489f518784863d840b3843322ae3e1c84e8c1d052a023c3b488650ef61f8c3b288730fee1e2489991bb182a0e0c17f831521a22e5a8aec71522ba19848c3515d8e2a45728c3c48308fe154420d83df0742105a84ec167213a0a4c8d88727230d45761f083e5074215448ae8416a30f3d84149808f0ed221943f1876510e61fdc3ad87151e0630ac60689a10e2a461c61c91b584be117c8b191a8a3631c9c8998f61011e1da443287e30eca21cc3fb87151e0630ac4d08c38a13b025c0518727230d3e1e8ab91b1213a027c0508097014644fc7c391b3a2663eac5e2509d8866090c8d88c1d052a1c548ab8f031ec2059c04787650ed221cc43287f7237246cc3cf87e30e2a154c4d091b508be27f420a84190742024c84e848d0cd2199458c51b3983a30445f191b3180546e61218f6102ce10cc8d88c1d052a023c3b488650f3e1f8c3b288730fee1e2438a91571e0644cc8dc91bb8e2a3c0c2a989a118220dfc7d5838502f62f028dcd1b5184946de5f0837f1f560e140ba8bb8a36b0a545f38c15032a173c1c182ff03bd46c61a7843293fb) (ReplayFast.packedGroup 6 0x1b1c38a8be3180618040ff868b07f9401689889e0983f15ac2b7871b0da61b1c7d583830b2e13d419149e18242090c08d856f09be1e54608894d172221ee06381630fd3023c8018104881f11d4090811b04861c6438a89a1081e19fc34186b10c06177c605828b17c5103e12187950236268423a81210e2a1dbc608840f1e06112c609476f8e321c541bf83830cfe1a0c1c282ff0d0a1ac42de86030bbe302c5f181ff10f5103e09082430f2a2f846088c0103fe25345c881631fb90486121811b0ade137c3ca8121081e1dbc3f48c1d0e7e116c6008667051e056c04787650ed221cc432874f0fc626ae025800507bd1fa61ed82430ad615bc3ca86c70e321c54368867f0d0641342de85e10d6226bc8d28581230614448d58c012216306c8a38c128edf048408d879504861dbc60e845b13c2457c60f476f8236048420782430ade137c3ca83db13561b3c36387150cfe1a0c34285bd0bfa1a6c60a8be7180e1dbc1bf81ff07c60e143f449ab8d9e1b1c38a867f0d0617f434d8be70516301a3f4c7e905621f543df476f87420e9c5e58c2c8ccf30547588bbe881f0484121811b0ad615c42b784df0f2a113420780c513c6307439f8bf118020a5434584830ffe1f543b79004881f11340908243023615ac2b8856f09be1e544f18c1d22be047c04789ab081d04861ed8243023615ac2b787950d8e1b4409091770cce27948198c1d20be413414a9183011e4274609903b1859460e08c815b20822efc853c315070542761d384df0ed22194875504d818a15ac2b786c70da22fe45f8903b8b020e0c18a8510a0671c5433f869f182a3c7c1bf46678242090c08d856b22ee03142b8856f09be1e5422689e3183a199c6098bf71f560e0c14a8bc305fe0c540ad90c11729199e3ca811b048615bc26f856b0ae2278c60e844d074e0f7c3ef87e310e621943fb87690906199c802501f815e024a4f1c44d0e2a19fc34186850b7a278a4f2ceb11f563052090c79507b6046c5eb8c1d08b604844f2824313c2307e81987e293c3116c1ed856f09be27841d083a7179610e41f24bcb8e2a10624f2c29921ea2f9a4f0c45b213904863ca83db02362f5c60e845b048615ac2b8856f09be278420781210b9e27945f082951f56023c0ad8bb88243046c121856f09be15ac2b8879507b62f5c60e89e1081e116c1f287df023e0474439808f0f1204824f2c3db0e2a10e42e7841917ba006412b49e387ca3af4241440f88b60f6c38a87650ed221cc43287f70fc611f41ef83e508360e84207843893c31e541ed811b17ae307422d82430ade137c1d383df0fbe1f8c43988650f121da408f811d011e048614c91b682371e5412186cf0d8e1c6438a846308da11c460e81211822460c08d8c030d5a1cfc123868b17c618040ff83fd93c619a44f2411b8f2a090c236812118220e0c17f8471183a11247d58bc102b6046c062831517ea2f2c5c9411b848611b4090879518223eac5e0815b07060bfc2388c1d08d211245f182990406046c0478c1f214d04863ca824308e2307423684630d9e1b1c38c8715024230541fe8c070d5a1cfc1238be70c02173c0ff89e10cc6278a1fec7950486118c0908c1507060bfc2388c1d08923eac5e2815b07fa031418a8bf9172e2f2e14a901e87fb048412184630f2a30547d58bc502b611c460e846908922f9c14c85cf0406046c895819517f104863ca824308e2307423484490a9e0ff414a812117961cfc609811f0692023c3b488650fc646442e5907e9797090c23884630e3204843568795183a0ff414a846908da112408c86cf0d8e18045e589ab20092f2e6028be5087207fc81d49ab8ed221943f1876510e61fdc1d3919107be173c26f8bdf0ad21a2c82241219356090c2348795023a04845e58c1307060dfc7d582ff062a0e145e190c717292f2e2248795048611c460e83fd052a047c047876910ca1f8c3b288730fee0e9c5e549ab8f2a090c2388c1d07fa0a542348449023e047404787650ed221cc43287890fc61e7c8db81950b9e46440ef8fa118250ff612184710f2a26ac1fe80c50e7e2fc21fec24308e2118c4d58795183a11a4236844902321c54826825304b2047c8af83fd180a2f940ff868b17d5457e147829917bd41360238bef17ba07fc2e7904c9357090c234844901221e548d780c517ee2fc41d3838306fe3eac17f8315070a2eec7c98b8d018e431c081812d0262457c3bb877d16ae00e4439884900f61fdc3f2841b135546be3ca824308e230742248091023e04748d891a7235e09c45f88bdd1f560a647d48bbaa35f1e541218471183a11a42248b57235e2d528d8c795048611c460e846908922fdc5f291af8532046a8d3c01f074e107c033875f0eba219443a87e30ff226aa8c1c46308da30923cac795012a460c0495197977a3ac4603519396c209c45fc518997fe09c45b34bd78d9e1b1c38a8bd6a3071e5405180970142090c2318c0716c209c41a78bf88f2b0d3c3ca508fa11e19fa8bbc71508320ebc20a87192266024c0578ecaa12f014484b817aa2e341dc5cb51518b7a44ac0ff8207181510ce0b28432a21f11b42388c2aa11f1a0c2f086b0a08b15c42414bd78cfe1a0c34e85fc93ff118c2388c3893570f7c88b847c8f2b059412187150f2a11a420c80191356095c4ff4bd3a1a601a24ffc3fb0e7a))) (q (ReplayFast.packedGroup 6 0x2794336c5f7044a450a1c4c7150256005412b80c11ede3da41c484690cda46fe0b48b9b172a42463198b8c8cdb441405184491ed219b48de808f0ed221943bd90910b9e2e6c8aec30b020519b60518449237230cc5f291bf0cda2e521c4cf6f07b61c54095801504ae030400b80a308ea112408d91bb08e6105c20d838922b92d9e5e4814516cd457608d91bb220a31145fd8be9173219b60ca830b0cd90e2688280a31ed2023c3b2876910e621943fb87e308fa45742a88b9b07122fb28decbff0b9e2f728d2c11b1ed22ed48de80c5234946f608d8bb50536028c2248f691742173c83091a5935a464e2349004a0c3046c86d8271173e2d3c0fc9060a2c7046c5da90058e4e2ec24f2c6d30d8e0c840f849e3852e2f724acc69d17651cf654e8b6102361c6c39e8ba7024e04ac06691d10236234c5d38f571ed21124235847108de304c60c91cb18211cf654e8b6102361c6c802873d13422eba39eca9d16c2401408d871b12b21cf48848bab1343049c0958093019a473a39ec715153a2d848028bd71e06256433f86830b7a1cf4149811b134246ec7fb808f0eca21cc3fb89e313ca2f924f1c685153a2d847b483ff08fd256638a8a9d16c2401433f86850d0616f439e8293023611344f191bb011e46f43b2876910e621943fb87e312b211fc8b18c2e96c3046c04f809701462f145b08145175d401608d8471237611bc23584490e7a0a4c54e808f0eca1da443988650e9e1dec80291d5234a2ebc8ba8f6f0256464c5cb51d582362eac7b7812b1726005406080cd16ee00847e2cfc50091474e0f982ff03d1469608d91bd175a30bc7b7812b172a464e0609166a00b1cf4149811b08e246ec224808f0ece21d439b846f08d62a748c9914517ce4014616519382363da45d58be3184604ac0ca840301820334006802116ed451608d8471237611ac22491bd175a30bc5f28f6f02562e54060830b22891cf654e811b0e36464c39e80c517f22e8c8d28127025603348e691d18126473e05780b902b1473608d8ba31ede2e3409580cd16e200847b4846b08e211bc8df8bfb2386472e20184e92393012c8e3c3df238b3ec43a74a9d88ca2a728e0c11b0e2a2e9c7f88bf08e7b464c08d871523822f5c341867f07b616f43ca873d17f22f74225829716a646ec4f251c1a326046c235847108de47048e191bf23760a5c8025193812e028c8c950058892046c047876910ca1f8c8de8baf22ea40147b79035172d470e08d871517563fc45fa51c182361c545d08ff117b946fe08d8715175a2fdc7f8cff1025546f67b483ff214946ee0b4816d17323dbc5d850a58e2a46e404785bd0eca19ec4398685214946e682e9190a0531c5481451b78892467c89f91569f7707fc7dd4f2788ca3c9a8dac0b100fd42468488beca36302c403c515184aa09645f547d1811e1da4432879f0eca21cc3da871503fe3dcc8a883730fa146be38a867ea357059c8265033a0660f827aac7151ea908f612c823ca2934524606508f8e321c5484743a987523a7a7ddc71504ae094c0c782591f7545de8d2844907b6114c22c917722662a7482f5177986a30b48bb856aa34b1124226845108963fdc7af856b221245dc6115183a30630e42308c2aa32f2fe42308bf4a30711942378c24a2eb11c42328c3493c715bc2b584df0ae2278a862d0c502f545c65fd846d17e9457e010804aa0ef05940b38c18a0671f7c10d8f6190e61d3c0284c1f8892307c7b08bd7129a40ca7b0c02f1ec2116c22b90772266417c4a68c2e983f112423a844d183e3fda87bc7650ed221cc432874f0f3e080c860c049213b000c0eb504da1ee023a81dc16702b62f1a81bc2911ee52a7638a8a9ca067112438a8bd70cfe3c0c34f8c3508aa30b2807cc350e4e30e2802c7150b7a171433d869d186d1fb643a87ec9fef1c54227844b205130a618081de93cb080c4f0c08f0eca21cc3a7804d000644aa3cac71504a60afe15f80928edf02e40c34735807a01ea207cbdd04e22d521fecb5b04e22fc2121c6d30d8e0c7c08a411b84861e5408d8095013e02840518667232e3eac5e2812188c6024a08dc2430e2a046c207812113c21cfc1bf86830bc226bc1cf412187fa0484121811b0ad615bc3ca89e521ea1c6c61284f30b2d103e1fe81210486153c207876f18521cd47588ff7129a40da7fbc65f048e2f8c60181ff201e0e7c45847358e2a2f9c6038c2522e207fc7818163185a115c39a90ab17f130a63b78243023643d460f476f881e197c09087950e2a30448028f031485103e1fe81210486046c2b5856f0f2a307420789e10e9a2f9c603828b0edd1d363a6837e93c3090c3ca811b0ade15ac1fe81210ae2137c6088667129a056c5c880c7020a1ddc4398789023a05da207c71b0e2a2f5c4f284f30cfe1a7c2cb43fd8242046c3ca83fd081e30742288c290e7e300414789e098531e5408d82430ade15ac09083fd081e307422880c508ea137c38d8c2907063eac17f83152306165c2798bf517260a548604c298f2a046c09083fd081e3074228917513c1103e23a87190e2a442433f8683182217841bf86b118520b0c10d88b287fb11d40908243023615ac2b8856f09be1e542078c1d08a2401460f915f048e0ff44a68ff7023e1a2c22890e09fef04645ef8ff7171e031c182908c87fb11d438c86ad0d9e) (q (ReplayFast.packedGroup 6 0xbfc02481f303d127fe3b488650ef61d94439874f170630ac0108049020a086426f8c470bce0fd23adc7db0cda0c2408d871b0e3244c44ff8f6f0eb605a40af91bb171e2e6c5ca8b871d6205143568b9708862d34345902c8eb70c2433687db226227fc5bb8f6f0eb631047aa475b8cda44c418487db13fe3dbc5bb812b002a03048018f6916ce10047bb825902560304093812d16ee3dbc04787650ed221cc432875b0e9e1dec8ea8b6b18162dbc0328b55009209d48594c0b811e1da4432879f0eca21cc3da875b04b23da40ff82ad0cc244ac0ee83ff000606441858069171209d45a64b6b971e45745ef4b678256030400b8f6f200a44ca4ffc11b176a414c5d28bad17562e8422b89ff02d246ec4a68b8493ff07fc050811b1ed21c5404787650ed221cc432874f0f3e27fc5c2830b209a075c330818f22a127fe0ff80a1023627fc065909316d527fe08d911f00922e7c00e80250332006c1d68ba88fb719b41848f69181603148298f6f16ee3d848df90530256033488283db20be42948e7812b01823dbc8828f692122023c3b488650ef61f6c8c6856e8fb74414047876510e61e243a78f6902560334093812d08c627fc3ed91a70c662d9c1c78174a14b414c09580c11ede0f6c82f8f69214a023c3b488650ef64244885863323160412885d16717f542468488b9aa14b2e5461784e90fd13d866028bef0c663032605c3090cda44c47b08c0aa0071c5412b900298170f6c82f811b176a2e841bc85cf02362e940ff80a10fa30c04826473d9ffa0762336c309023619b439e87d1211e44245d581270256024c06690a48fa31cf433683090fa23dbc093812b16ee033489687190e2a1a0c33f8093214a1ac430185df18162f8c61b8b93a30e2e4a852c71b21491f46896811b174a2eac5d080a103fe1f442b78505170a05a48c247d182362eac89f8ba3032a2e9405091bb17623ca43e84feb8a6a3a7a39ec66d06121c6c39e8127025603347f5908f0126429605d80b102b13fae39e8f619ede1b4c363916298832f948c38b94986f046c36386d102d2057c8dd8b870ade15ac601c5830a212dde04f80a11fd6449239ec66d0612046c38a8ba5175a0a3439e908f0d0616f42f08bb3228e057c8dd8eb1173926b67b087de8e7b0e9c1ed811b1ed21b3c36387150d0619fc2fe869b175e0ffc8d0466d8612046c38a844908ca11c42378b61237619b47b7812b002a0304066825716f61cf46018b9316ee008404787650ed221cc432874f0ef6424c024810323a62f8a39ec3090e2a19b4095801504ae2dec0668f6f023611c48dd84650e7a27942de85e113592dee885913b17dd26b68e88c37185a451c60347db96c2457c5b8473d861219b409580cd023611c48dd846516c21124896808f0eca21cc3a7873d16c22f9c5bd9093180d1cf6184912d08ca2d848a2466d823611c48dd846516c211bc2248091174a2eb45d78bab051a42948dc841b083a107c2de8ba9169e00f403e8259071642b2184c11b1ed21c5439e8309174e234c60e812b1eae005c33682950c66304c20c844908be11a45b08c1902d63102336d1c106131cf438d87190e2a19b418480c5134226b48298475082a10648b6809286130c2439e866d13421f6a899cb9b17fe2fb46158169061606548ea877d10921e840ef906f8b7a0fca802c12b01823dbc7b484570c662f745c6830b02061df4424876b011e027c04b8bbb028a2d5a3edc11b17562ed4186cb5320090c2639e91310cda046c38a906f0ade137c89983fb082a106420d8019002e0e841d7812b17522ed45d08b11004a116c1f387df0fc21f9c439887510361f6c39b87a30792095c08d8f690b3a2e8c0ca8a372152003410381f9061a0c242519068a26719b4837856f09be1cf489886d30d8e44cc7b79163864e0ddc478513387b6417c08d8bb517422eb482985cf074e436c1f38b9f0fce06440fc881b0f460762837c73d0cda458c4d0c71b1341414e08d91588cdb3da438a906f20a603143369183232e18cc8d28c2308c230b2336c73d018a26b47b7812b002a279436986cf0d8e0f6c336510f971a431c5dd49ad82363da45d78bb5226626b2829c11b20de27fc8dd873d1ed21c5489890532306443c7b7812b002a030412b91970c6645948d2cf03226630928b2d00316c21184611510f975e11845d549ff82363da438a846313fe11a45d78c2d025618cc00a825717f1414e39e906f20a644cc8075053823646ec39e91311ed21c548298f6f0256005406082572006027c04b916516ce18cc5e1814516bd414e224811b1ed21c545da8ba1135a436c1388257173e2d3c0c7809720a541be39e811b234a443c8dd91c3018a4414837812b019a0314882811b2376028c2248f6922ca023c3b288730e9e475c31990298e4e40a28ebc0a322be2e0a8e1c11b234a443c8dd873d2262475a887cf69221e2d4c23491c30c66308a8ebc0a308921c548378f6f02560054060825720063c0c5f18b9306163fba801c4491ed2400c047876910ca1dec8ea863317ca45745ca51d5973645745f6500388922f745c6830b011e400c850506f8146112408d8f690e2a2eac5da8f03135a2eb486d827104a62e7c5a78259011e008c20f906f00d1474605184492372473e5bc91cb804231028d2c6d30d8e1cf48d28f6f071204ac00a86cf07b6) (ReplayFast.packedGroup 6 0x306c0ca85c503bd0e265f283098a6e2fa211fcf630cf5071e5fb903f1745046e184823f02360dfc1c1838505fe0c540e383891f5641043db846913410e260e3811b0cf20c220e3c30902360dfc06283890b0a0e7c0a28fb30e9a0d444db81c71fe51d3608d83090b0a1cfc1c4812706fe0e0c1cf817d012611c418a823f171e05ac604458587120c2408d8383062a0bfc1bf8385018a3eac4d089ff0f6e11c401743898612046c1c18315018a08fc8208ffb20a63eac3ed411b86121d341c4823f01060224184811b17422e942c28ba306fe0e0c1c282ff1f7516161c4811b174a2e840ff87150b0a3c0c5d583fb047e022c041808906121e6c0178b111ffa28da3cdc23f01060224184871508d60dfc1c1867f070a0bfc34291948b0b16143cd49ff847e3da47c9863321311ede09580c1024e04b47b7823f0f6e431c0b58bc68f6f2e1c0b08b988f370e2411f808301120c2408d871517422e940ff879b1eee095c12c837f0706063c7ea479b83fe046c5d6823f01060224184871520a62e8c1bf8383070a0bfc8ca8f750d0a1e8c33f867b1036119423785bd0fce2ebc8c88baa871308fc045808301120c2408d86d30d8e3eac1c4838306463dbc5d08b9d02c22ec44a68bab048a00bc82985cf20c109162388bd6847f0c2411f87b70f36091433cc6790e7d0916184823f0f6e1e6c1c1831505fe0dfc1c280c51f560914093812b16aa268409680c108d6443c14a802e848b08fc18487b70f360e0c18a82ff018a1c54781811b1ed22eac5d18b8522ee27fc122808e93ff1d943b4887310ca1d3c3bd8fe300951ede184809f014627fc8d98b768f3708fc1c4c30902361b4c363838305fe0c8c7b78ba1040601443a788730f361ce414882991746467c5da423f86123da41c480c506fe0e0c1c282ff062a08fc5b08f4d13fe049c0958b77025a03047d58a9d221e18cc017423f86120e241c1831506fe03143db808d16d6049c857812d16de1cfc1cf814502fa024c11f8289239908fe7b48b7317de2d64010823f21a92dbe5b5812b0182049c096830907060bfc1bf83851ed23eac122910e96d7046c7b4824517451ede184838906fe2dac093812b01822d541cf817d01261124047830907060bfc3b2876910e621943a7877b02060c241c183150236011c3db8b8f20023f0a5aac12b01820054093812d061242bc1c183151f56268404884491f52023c5c38b6d00422d525b5c30907120e0c18a82ff018a046c5d69053170a2dac5d290270892114c8848baa96d70c241c182ff06fe0e1408d8fab153a2e745d7844b011e1d943b4887310ca1e243bd817b021215c42bb905a87130c2436986c7071227fc3a2cf6f0e8927fe050809f0612046c8128b9c87130c2436986c707120e0c4ff8f6f064527fe08d8bad17420a2c1488299174a2e8c5da90db04e23ddc54e8b9f169e09645d78023223e107c5e9474d9ede25221c4c3890b0b3dbc4a4830887130e24184811b174a2eb45d0858508aa112c5d8874d175d16160ff811b0612023c8558769174621943cf907307050e26184811b0da61b1c1c182ff06463dbc5d090f7183e023a184c11b0e2a0c241c48ba71802234c7b7812b16ee005400b80c10b0a304c7818419082e3044224846b08be11a420d825722d2307460c816b16d5161608d838911a62e9c09580c1002a0c245bb8f571ed216145f080c517e22dec3198c1d0cda1d6c0b5815d18322efc3edc4711d62423a3adcb55011d19b62248453221230422c2c11b0712234c5d3812b019a2dd4093812d06122ddc7ab8c0121261d4443a875d0b0a05ac0ae8c19177e199c0a28b5b083e019a2c2c3090712300408d88d3174e04ac0668b7516ee424c3a788730eee1d9414580c1011e0414224845509be15bc60c43898612046c38a866d1e060e240628b7b0cf21d6c041808b02be46ec234856f0ad62f2c20a8c3709be0e8420d8f6f174a2eac5da8b9d0b0a0f7c5d787df1d762d9a3adc7151e060fec08d875b1ebe2eac0958017083211a4814475b8e2a1f6c3ad812b16ee005c06080cd0832105c224845f08d2106c8a489ff16d7023c3b2876910e621943fb877b16ce2e5c8b38c3496cf1a2c23f49ffa3962e0a3adc11b174a2e145da80a108b6023c3b488650fc61d6c5e583a107be137c274856f17611f6e08d8f6f174a2ed4050845b011e1da443287e30eb62f2c00b83a10f791d6e08d9193176919e638a846b2346423a1c4c7150cda3c0c184811b0712020c04591bb08d215bc5e58c3709be0e841d78f6f17522e945d58ba1004a07fc8e3804c87130c2489687150cda3c0c1fd811b07123d545d58be301423dbc5c94389861219b489686790e2a1d6c095801708320e2422f8469201d1d6e896867907f6046c5da8ba517422c4422d80a103fe278233cc7151e06046c235919f1796005c1d7812b17522e945d58ba11746009405081ff009a1d3c43987650f36023c51b844d0b7a17145d786790d362eca336cf690cda1d6c06290531ede46fc336875b018a414c09580cd018200541848b771ede3da488287db13fe3d7c5ca8b7900423f645aac7650ed221cc432874f0ef63f124ffc66d0eb60314829812b019a030400b801506122ddc7b78f691ec244143ed89ff0802023a4ffcf69018a42443b2876910e621943a7877b13fe18cc5b890a10042))))) (q (q (q (ReplayFast.packedGroup 6 0x1c545ad844302aa107c0988990868f004402c430d9ea6303a121c71b0e32110c0aa834f17f22eec5ee8b57171a107c098830b12f9071e1218347174e2ed418681c702360d1c59580b50126090c5da8ba1175a2e9c138871b0da61b3c36387190c022eac2e789ff064e2e141858b5508861c9c2318bb0868f0d1c20783db16a645ba207c1c704760d1c1fe90db17a200a45f082431486307460991310e2a095c0c78c11074e173c4ff8b91018e058c006873710ea1d9c3f0808f206a027404c866718310d1e12181c70e2a095c008825304b209c486d86d30d8e05941a383db16a610e420789ff064e18c402f8723205230ca391c7190d521c6c221917916ee2d543348a9a80bf02d4008805e8c6302d436786c71531103e08d840f167910e605e8efa881f046c5a3845712fd0d1e1219131038e1c54138871b0da61b3c363871920be18044ff83270c62153c5488443081e2f945ca8c33087230b45af830b152e2a4c04e834708661294751440f8e321c6c13884430e2a094c12c82570d8e1b3c300818f04761c8c1bb827104761c545aa8b5d081e2a545f34b558e2a2d525aec7150b9e30945ae8a95883e19a454a4b55952e0ffc5494723973630e48c4910d1856031c5b04631848645f40e3871521b609c41298259048605945b780b50d8e1b3c300809308e62d544ff86d3064e2ddc36386cf0c020c2438a85370a7231148438a970c620d341a387231d3d2dbe82f811b167a25fc3ca8a91817a04824ffc1c70e2a27fc12b479582362d1c3938b428487071c38a825704e21c6c36986c70e321b4454e84430f2a11c4237824317622eac5d38bad17422ebc5a789ff083e0c9c5c28515061613a45484243838e1e5423784710486278a3cac7150f2a19fa121c243153a1c540e3825704e208ec122915713fe2dbc5f28b95184630b45af8c2f052e0c2c0638b8389d202748464b6f848a09c454e871504ae063c129825921b645ec0638537186a309c5ec8b6316c30e9c014841f013a01a400691730ebd27fe00a86d30d8e2d824bfc11b16622cfc5978b25052e00a420f809d0efb438c03441c7838e090c08f915884871df45d381692376090c5c2477d82ca058c83b8b910487253412241c785b6046c36986c7038e0c9c121915913fe2dbc1a78b3718262f8460e8b91016a18cc18280c702362cdc1ed8715023a45bc4bf846d0ade419426f810b0efa21243d08f7316f307cc02c4b1d86022c725bbc53722f60c2c5f44b6f93fe090c36986c7038e0c9c36787150c022dbc6098be1182230745c885cf0c66420a5b7c24313fe0d3c8ac4b1d86062e2a4ffc24322b21b4c36381c7064e2fc45fb8bdd171a2ffc18589ff16a6455254cc059045e17e24ffcbff0d9e1b1c38a8bf50c0246f454b8959869a0d1c29c83458e463e1a121c11b04862e9c5d68b2b174602d41c48f690c6a09145d88725068a0d2c7f54243848627fc2378b5312b127fe1228a9893c7304c4d0c5371831267e08d8c428487046c5998bf7016a090c1c4c46f0125090e122903e838f0e240e3915904861f6c4d042438122071c1c4871b1342267c12189e308da118427c858f2109278e4d08243012227fc75885651da606348328f49045e0b0c4f186c70d9e180438a834f17c2305460e8c1b210e18cc3438b1c96d70c045f6499f8712071c22482db13fe2534231899f18262f94611879b1866023c3b488650f3e46b4854499f8d8e071c3678389134227fc4a6860101221c541a78be1182230742e78633023a419c4cf4b61863e043a4ffc9ff22fa304a5aac22f16231a9c31349a182360d3c59b41c7838e02e404981c70172046c36986cf0d8e1c542378b11165626dc18f810f001e3d2411789a0962311c41c48a9993c627fe29b834f1831278e1a78c12936f419c77049a1858617f433d47b780623b420e3ca9d05b6046c3db8b2b175e2e7405a80a7038e024a3dbc7b717ae25344acc11b18861f6e05a80928f6f2a7416d8471038e1e6c29b8bc7014e45d23cdcc2d014e2f0a3a6cc15014e2efa33cc11b165a029c59f438985b6046c5998bf717ba0e245ff84570cf21e6c3a6808f23022534758856f17ea2fe426f83a7237a02741f38b570fce00c47a5881b1d8607cc3d1908117991d363a68bf68f37046c5998bf717fe115c5ee8bf105b61b4c36786c70e321e6c04791810a9e253475891710c022fe48de809d16ae00c47a5822f063e1aa45fe83010d0e2a623cdc11b16662ffc22b80b517e21da443287e30e4e45c41d391bd07ce137c02b800f022119e61c4811b166602d433c80928e9b2ffc22b876910ca1f8c8c0894d0ade2fd426f83a7237a0f9a33ccbbb17ee2ffc22b82db0cf2023c0538bf908c644bc5fd467997fe115c3b488650fc644bc8b883a7237a0f822c2c03700bf08bc02f438982362ccc05a809317ee2e8c238903e85b70b6c149829117c10b6e4f18bf0838f11c40e3839b0712161416d8ba68b0b1124237808f0ed221943cf8471023616140f98679166e2f84608822f146e171460d4679a35a14dc1808be88b0b1124047876510e61fdc2388091153a0b44342834f182a2efc87d8c1887131124237808f0ed221943cf809107122e845d58739032a077c0f985c512b20b421c4c449011e1da4432879f08e216140f98f7307111616237809105a21a741a78be11822) (q (ReplayFast.packedGroup 6 0x17c1a681c7047a0d3c2074539832e072a207c0b702ca0e740628b7b17de2ffc5dd8457014a0e3c207803100b207cc113821f17fa1a2489c440f97761c6c38a81550a722d5a11ec1c702ee017c1ce80c5069e1c64356871517de2ffc5dd8bf9071e1a2c4ac8ab8838f05dc02f834d02ca03145bd871502f2071c23280b70cfe1a1434d834f04790d5e052809916b108f65f78bbb22ae2ff4052808f0eca21cc3da910303e608348118bcc838f05dc02f80c5211e11c44bf405f82ee046c36786c7038e08f402f8b3704460d5c02f8c1302ee03145f8823d183a18cc08d8b37016a088c5df8f9f081d0d5e5a983570d4e17dc0f580111d65017e02f8177018a30c202fc177069a017c1a780b5044603145dd80991f3e2d5a02fc177038e08f41a6805f16a602d411187750eef1a9c1ab47758d9e1b1c2fb8631868e07aa02fc177038e08f41a68165069e088c06291690e322ffc5fc84570c622fd41ab86a900be1ce62f381ea8c630e9c04787650ed221cc43287f70fc60d5c3428bda86af02d4111839b05a10d360628630847b071c0bb811b0e2a2a7423881790cfe1a0c34285bd069a2cdc609866d182a1d346088223016a0e9c1f087df10e61fdc11e847e869b05dc38a81c708e21a0c2de867f0d0a05e454e80c502ca0d345fb8c2d0f36308c149844d011e1d943b4887310ca1fdc3f18483222e0f921a6c16502ee1c540e384710d0616f433f868502f22a74062830d044602d41a7834d018a2eec5fc8bf5014e0e9c1f087df10e61fdc23f841d1ea62fca1a6c45308963092186c11b166619e459f8b3b0526090e22583a72091071e0e389e2847b107418641c782ee03146188177018a25fa0bcc46f221105de0bc8177038e046c1a68b2a82f305dc5d08bad038e2e9c8968ba51ed21c541ce8b9d02be0e3c052823d048645645da8457011e1d9443987b506ae05e47b6910304b2198489b825486af2ed45d28ba70da61b3c36387190d5a2ebc3458ab50eea2a543004243974e3da42008243014a057c1c78715055e09641ab82411ed108f60e38177174a2e740528ba702be2e848968bb11e52023c3b488650f3e3ae4180873882f3046c59580b703ea08045cf8ec1176505de0e3817902ee0e6408d823d166d1c8e01b8eaa82ef05e45f081c718020a2c6098bbf02b602940bb8c1d1486023c3b288730f121ed44f1839103fa0ac43458c151d5e10ce2b8817a82ef30045df80a502b62f84145839103fa14dc60c87230eee023c2298c1102362cdc60a80b708e20a2c219868502ed1dde23880a505161c543b288730f6a261a391cc01177e0294391876510e61ed412182b082ef02940ad811b166e15ac2b7894d0ae2137c5c880c7020a1ddc43987890f6a05dc156812d026209648358b5a886711c48d7424388e21c54342867e82f3071c08d824302f22cf41a6c399047b02cc4db417982f2071c121834d1d6210cc11e477586ee2a0a219c3990da61b1c219423da25a059438a8c0d17da30e422580a9011e1da4432879f21ce2dac1c581fd0eea08f40eb434d82f245f41a681790da61b1c7d68433863e260a1a6c1c707310d163198c448487071c08d8243167a0d146184243838e0e740bc8243069a1e54184843307162f2436986c712c22534193898392b22a024b0cbc917721b3c36387150c022f042e78959156510ce896811b08663d1c598443392c23d1c0b280a508ae023c3b488650fc60e3c08d89830ade137c2198b29129a2d9459d498382361c54231825304b2402a4b0c11b1e8e2d1a3cac1c702f225847a3879492c30e7438d815512c225f629b8bc692c31c541c78fad0a6e2d8c29cc13112b2260a1a6c11b166a0d167a383098e321c547b282528487071c1ce81790d9e1b1c38c90dd12fe18c412180ab0126118c23686ad0c020d3c5ff8bbb17f20e3c3458ab48487071c0bc839d21ba1c6c0aa834f0e320a0c38a8bff17762d5c1c7813112c2260c29c835f069a0d120bcc1c7225a059438c871502f208ec129825704b206641438243015a46dc049897d08ca2f946028bd5185a07d4184497d8e32071c38a817904a6095c0cc8287048602b412c823b225a05948db809308e23ffc29b917514560c26054838b1ed9090e0bc871504ae066412982590476071c896816504862f946028bd5178607d41c780a5236e3db2121c1c702f21c6438a825304ae0664143818f04b208ec8968165023646dc1848471012602ac1218b34861344b40b28fff048602ac049846506120594896897d0ed221943cf876510e61ed438a8c290b7a19ec3428537178e2f6405281f52205090e08d8b31165a3f2484d838f1ed905e6618824302f20d3c758903e82f3071c121897f069e11942b58571073a44b45f78bbb071e02940b286d30d8e04740bc878f10921dac047840122ae2a0454ac94d064d2a4e01a8eaa93231dac0474243838e18c4121897f0f6e26424ffc44b211526461a784710ade137c896816517de2d5c5fc809b0896023c8a6876917ea21941d390ea848718c47a3824292ff0d3c81f497d8e46301c5e28c35014a43c2391c44b011e02a40538bbc8ccf02ac8274243838e0e7438d86d30d8e1c64221866708e215ac2b7859709ea0c9c1214667869e1c6c2c98bef16ae2eec5fd8bf9083e0e3c2bb8aac8c63046c1a78b32881f3054609871b0e32) (ReplayFast.packedGroup 6 0x2d345c680270136097c1bc877c805b017c08c86d30d8e3dbc19082ab00b20e64014830d028a1c6c38c8b1d06ae103a014c05f02321b4c3638f6f06420aac02c80e305b607cc01488d3177e30040ae802d17c2031410f8b7b17e22f44319825b183a19b4808402d8232234c0ae82ab05161004808825904823ddc5f8402985b607cc02f805901c6046436986c71ede0c8415583990e3210041ff802d018a087c5bd8281064e071c0148bb717760e2c181825b13f100a60b48b7b02321b4c3638f6f06420aac0148f45011d071e5de8bef06060e72047c1690606023a016c05f0da61b1c7b7832100b20e6416d80e305ee00b2047c0a5071e3db40478769048221945b8877b038d0d5e221872308890bde7b7811905560bdc29a871b0d821b4c093812b002a03340ac82f900ee073a16dc05f00b20b6c07143458e361c64759844285b7017c29a871b024e04ac0668f4b02b1038e08d8b3705b62cd2016c1f30232038c2008403005900a61ab830900520e3c7f98f6c80532d645e78bef04c600a43be402da25a0c9c09580c1019a0d145dc8bb716da0c2c0c8802d03ae0ff600687410f450d1609580cd024e04b40b4912d1ede0d14052838f1f4d0d165ef8b73179e43bc0c88f97038d0c9e7b78b87171e2e240af80a5071e3db412c825b1eee2e3216dc28d05b50c360938143025a05147b7811b166a2ca484f8b25164e0a340b48027061a01943ae88750ece27fc0478b3f08aa3ac45a1430d8236096412f8f7716650b6e7b7811b166a3f245948b2d02d20e3c8578b270186046c7b78b29024e04b40ba878d0f1e2194424877b0ed6041404784df089211542b78b42847f02944ff85791f1a1d920e3c0c30205016602f8f6f0232046c36986c700b2031411f81f30f5208741118321166e2cf45948b33165e071c0b482930c660c0c0a280b9168e049c09582db028603041c28fed164d08fe02c805f1ede1b4c363812b002a450a0e3c059018a017c08d8b3d1666071c3198b46847b0d145fd41c782362cb40af80c51ede05e454e830d0b7a071c4f2405980be3dbc08c811b0d821b4c3638327047a0514093812b028600544fa8059047e234c59b8be116b62dd45f882290ee60be45e890cb060a0ff211fcf6f02320aac0a2812b002a27d411f800f0172015a1fec2ef13cd016602f823d0256003c05c8f6f0da61b1c193811b00b2015459b40598256003c05c814502320aac7b78059047d0b6e09580c102320aac7b7871b0e322a740498443089211c423791bb081e2e546168b5f185e2e0c611423f82361c6c38c8b31167a2ca4599830b0c662d1c54e83ff088623ca11ec05f1ede046436986c7064e0aac08d823d11a62cdc6098be1177e057439281f3045208bc5e88c1b060a064416d823b1eee0ff415c8099047e44c460e8a430b8644aa16dcbe105b62fc47b986330f46307440d8a9d0eda30543a691268e4b046c3928b36847b017c7b786d30d8e0c9c11e80b50a6a015a392d0c30a6b00cc38d8b08873b0e3412089f8847f1c5411f42f787fe0bdc181839c881f0ffc1cec37114fd0d3601a8ec285ef2e2c5c3838d060229fa11ec11905563dbc08d871516622cf45968b29052e057c1858177168e18cc7f88b32838f0054095417782361c5454e8b3f0cf2112c047876910ca1e7c0bb81df031e065412b8b3282ef046c38a85bd0cf61a0c34e846f168a171459d405f82361b04369871902ee031402f8f69174e2eb45958ba322b218d40bc8bab08a6071c5d2823d069a089c10f89af07322e7c14082f717620e2c12d89e90e4a14d416b835d1d3d0d3608d8775165508f65d28ba7018a2e8c149811b16562e740af80a5071e08f40f9821f1d9e3db211ec0c5174e2e740af8ba305262e94052838f073a046c5958fb7174a03145d18719173e0a0412d89a9215a08342f08bb2838f017c5d68177018a45640bc8bab074e114c5d38ba30526046c5958223016a2a745d781c7047a2e720e3c71502be029c04787650ed221cc43287f70fc60f842de867b0d061a1423890fb1761017e0bb80c50236017c0e38b3718262fc41a6879b044e14dc60c89af183a18cc207479b838e05dc02f834d02362cdc3bac3990ee91e561a381e8869b046c1a68b36838f0d3c0e347759dc241947a441c782ee03140e38b7b02ca017c08d871916662fbc5fb877503e6087c1cc828107161edc5ab8ff3013626e42008f6c8eeb071c0bb80c500be0e6408d8b330eea41947704775823603147a48b32838f0d3c0e3434d844602e402e41c780be02e40bb80c502362ccc1118f9f02ee03145ab811b16662fdc02f871b0d821b4c38c834d179a0bdc0e3803320ca00dc5b88bf3088a04d4177842112d908f67cf8223047a02e40628719069a0a1416681c7002207ac8668092869b088c815423d8e2a178487641c7844602e402c405f82ee031408d87190e2a017c0e38b37182630045f8823d183a18cc1a680b7081e01640198035006241941408ff316a2259a207cc1d018a2fc4600811b166e1c6438a8227043e1aac60d8bd105021a2412d8a3a869b071c6098177018a2fc402f823d183a18cc5df8c01073a1c6438a86ad182a1a2c1c88ab8847b30045df80a502b603145bd871502f219b460883a7011e1da443287e3047a119487e8682847b423c23889a0838f05dc0628c3102ee))) (q (ReplayFast.packedGroup 6 0x1862479c25b032623ca2f7c5a905ed17a62f485ef0db52ce62d586da966f151c7a04b359f7240da599c5490e412cc62828110965f0ee41db86da965b150c21e4b2b840640da594c4a909a90c9e1c68326964f11bc1f94b2585ba3c0258ec0bd22412c2623683f89573134c3904ab584060142033c01f0846012c869806695671d643ef8482955b05343904a9d8ca6193254dc69d05992a6686b8174952f1a943904a9584f21c82541c5470e412a0613c864d0dae067417c81cc94ff03d407e80cf1e01290e05a805694770e8c1ef4a358ce6024a515c6570e411e2e83a878a943f21fc1ea49ff821e003c02b49f9934e0d4a4fac1d900160f824f4c4710d01279e18c83110db52796182879b13c73e540ee49b98ca219324a6c94d206d26de3d487a0935f0c143cd49a185ae0d4a4c7c6850c4d26362a384d6930f14141f8498388c212524bfc09500a125f61d684f307e1259e00c83d292c3066c0e5495d8dba1c824acc19b039d255e1d183e0929b1e843d4833c91e70a2480c824891a7005406a82f9039d221e1c2837a9107195414148818176061a43fc3b307621b6a13ec03b04fa10ec03e48758092093c3cd4873a0f61ca2436cf830eae0122192c0bb0929091601c8244863b0c74366832490cb1c1c1a148638066015a430c28b2329217e0ae8fe090b7113c87d4857851a440a426c4552069212e2a58f08909315247864845807e3bf2421c15d020920f60ae9110907711341f0483985223f9a41bc3651d0120d6436885e906321b441a482990da20a2415c86510711f2e43287ca904721cc8a0473390e61cca3f5c87310891f6643987ea81931f6406447c78fb21f1a3d9c7d90f651e1e3ec87869043208c410481990462062404c82310111fd641187f48f0b208c3c2481b90ae210a407c857106d1fce42b87f28fff215c4154737910e1cda3f7c88710791f8e44388308fab1f5442647df8faa1ffa3e7c81b10951f3640d883a8f6f206c3e747b19092203a3d4c8490f991e3e424878e801b21d4006479790ea1e5a38bc8830e2d1e8e44087168f3f21fc38b46bf90c61afa3b8c8610d7d1cde42d86be81931dc4064400d8e6e0032399c73300190c9e04f83268f37031c7e0477d81563e7a3bdc46120791dd62a48f2e8e1f1bd438747738dba3b5a3b6c03f1e0d0bee37082fa8c931c5432444d78dbe135a326c7150c99137636f84dc89b31b7c26c44d58dbe135226dc6df09b5192e38a864a8c9f1c5432746478e2a191a17cc6e105f10bf637082fc8e1b1b7438647118dba1c42016c3fb00591dae2268ff68ed30ed47754767816e3b023b2c0371da11d8608d8b468ebf046c5a1475d82362d023a6c11b167d1d1608d8b3c8e83046c59d472582362ce2360c11b166919b608d8b328cd7046c598466782362cba29ac11b1659103e08d8b288807046c593440182362c921cec11b16550d5e08d8b36868b046c5a2424582920912193d0d900910c362bc909685ef169c00d42db8ca61c82155c8570f6109c60509092848b02b403d80791d2a061a11ec65b0501071e14680a5071e0aa20bcc00f1da105de2c18186828b07fc89140e382c6016618290f8805f0c041818d72805b00a436986c70e8a00a41c1802906fe00b405a802f1eee27d415a8346805f00b402c802f1ed1023e05a805c80b3199c01480b500623f4c1bf402f80521b1c36983231f561c6c367871902aa01644a682450c0200bc8ac863317ba2eec5ab8bf50262173c54883ff0886263a02cc71b00523eac0aa802d016a0dfc38c8059173a2ec45d19159169e2a742218baf0b2615dc20f898d04822d4450f82b5203901660148fab00b225f202fc7d50fdd0166014802d05fe02d404984491f5640ec1bf853707fe2fa45fd823d16c60a4454e8131013241c44ab801d16f100b6014837f1f56046c38d8b2b165a2cc401690db04e23ddc5978155164a3da415a82bd057607dc098809312ba310c3318471168d00b60148fab05fe3da408d8b2b165a056c08d8b3116660a443198177168d00a608d86d30d8e1c6402f81191ede01641cc8321055600a459e8c13172a440401680c517ee090416d8283050200c40558fbe805b1b4c363805f1ede0c8402c8029172a44046028c1307160a3408c82ab17ca3df40478bc3028a2d7c04d802d06122fda047c02900b230147be8be50da61b1c02f8f6f06422e548808c13071605a41468119055602940168bf71eee0964808866b236e30ca016cf7304823f3a014c05f02321b4c3638f6f06420aac02c811b00520514093812b025a050c00a802d11a62cdc6008b5b16ea02cc04d8027011e03145f8863304be307403281790cda1d7c04981f11822219423885bd0fc640d460c408f80be00a40a2802d16b6049c0a18b75004e04644698059180204ac00a812d0e2a2f8418281fd146a0a2c04d8f7304be1d82016c02900be049c0a1814502321b4c3638f6f06420aac02c83990e320c3420083ff005a03145bd8283011e038c0e3821f1fe60c0c16dc37113f1071e02f8f6f00b20e640148145024e050c08c86d30d8e0c84155840107fe00b40628b7b011e0c34095800f068a0c0c20740e380be3dbc02c839900520514093814302321b4c3638321055610041ff802d018a2dec047830d01661c6c38c8f610606103c04984650885023e0628b8f16d2) (q (ReplayFast.packedGroup 6 0x6a746c6e51d1a1ca282fc3ad1d4d416e28f8f3ca0a7177c593504f833e09423e8c2970fa1410606d812aa07f02cc02e495f88d215aa4aac6530b4e102c323495392a606bc0d8895e92a7254c0d98954a07b0b2432c82d0a00702e40c2818d05920b442a29002864f057c193503b832e07c281ac6c90d861b3c36a8225205b3d0c0f5502b816a3f9a7e9c5cf1fa540a62a384da8973128425c5025825a048a2c3c5870e4140760ae80a50fd1019604c8064a0333bd41f3501582d6459a807c5491731402e145904c89033fe424050058cca174a51bc291146d400e32c8720997700b43a24c5b9976108462d50018daa1b242884fff8dc23a922ffc297230917ee2ff86c90bf531ce2a38b9898c705746654c619fae040a626c65b00ee111a625cc4b18c631240988c609897312c626813518e5312e09b812f18953fee0d985ba96c3002c0018b609fef166c2d94ff38dea1c327f8c49f09712d561d18b549fdb446c1564feb8dee1c327f3c22f00b91e56111879493571d543f289aa9fc7190c32285f69fc30e2c0fe82b09fb313e40884fd583223f4e14c81d89f9f11f47e4d18f0ff53f1601b805a9f87179c61b4fc1812206327dfc6770b4217da7ddc19f04e6094432882cc9f5b02443414fa9875e10427d3c15f071a3e9a7cfcf4303d13e5e1c5821705613e4e0b58a3c9f1b12bc7c3c3bd0db53df6067801105be03ca7bac29103bd3b263708ec89ee705548578b569ed311ac31f83bd08253d963cf881b0c6d205e40d88169ec71b9c3844f6189523d7e37e86da9eaf16742d94f558a8a164a7a6cbb50a292f962a98be50d721ad431b8f7b0e512f962a98be50a753d2e2da86b909753d2637287089e8b1ae425a85b89e5f0db47974f4182aa054c01c807c9e5f018c214c79f0fe610a2794c6fd0a152ec62ce8bb10c6d14ee2a9853a9e1b196c03b82829e130e6414e86909e0f20a44294efd9dda2f4a775c1bf04fd35e66c283011af13b8e16c837719ed3b8606f84ba9bf71bcc3864d839b060c146fd4cf199e20c146814ed78c3e07c2768c2cd073d3b3e2938ba697bf0ddc5ef4ec3878a16ca75dc80909713ae62a584429d67197c39547c58ffe1f12757c5410a462e62751cd2f026233423c3c7170f0e04fa74ac59d0b693a0625084ba9bef167412083ff0c75202e3e3880a9bd7175c36d4d958f3e1d243474d7f90aa1e7a6bac79f0ffe16ca699c1af17a52d8e2298b6299fb41ec3954cf786be27e2656ccf7195a34cc09a8cfc99ef33dc6ca4d73869a0e7a692c01f0096434c8d4474b8e9612ea5c6cb8d10f9342e5d484b899ef349409b8cf6995b04bc0988cd8988f067c0f54c45843a14e2621c197043a07aa620c66918731d1c4448c2e93f309044fc41a5834a069c36d4c37832e08840f54c358b0615b2399c1910e652d9622b8b64986711544114c31852e05b482841b783f206440db4c2f8dd61caa616c46f07ed30ae3538461092d309e1378c2583320932611c01717fa3a1c07a4c1f983e32b41018df2983f085c0fe8215193930763088ae48ac315844334b6f8a8a148c2548b6e983716742dc4c19883e107466d4c158d221d244374a7394e614f2609c64f0ca61042608c0bb015a3382607c44d16be0f92479c63311e530361478dea8f5f1f543d74c0b807e03e2604c5f303e1301e7818f05180b194c3244c018186031c6664bff8086006a5fec5a30df61b6a5fdc0910cfd2fe615d865b00de0a0a5fbc2890326096c1244bf588b617041f04bf3812218c25f8c68b05612fbe069811697db13cc5f4c46d07ed2ed62338bb497cf057480a810897cb206444788171036198c31b86b30e512f8e13d8be1815e01f25efc2410cc6387a5eec39b02961c825edc54b00ee05625ebcbd7073d2f661b78ee297af2a442cb4bd5860635d25e9c59b0b692f4624f851909752f3e2cd86650b6a17545e6c7e310492f0624f8bc09793209c2da4bc78b3641a25e2c57d178720844474bc18a3229e425d880511152efe36682f8977b15043904bbb8a82135207ec0cd024503de07e800f01ed2ee6331872a976f19443904bb5876a0fca5d9c4d50d963cb25d8c5b3175f20a442043d983563c021e7c3cf00260f625d6c79f0e921a4a5d5c0b100f92ea640487a2974f1bd47964ba58ea6209c2d986b909712e8e38a872097431bf428a4b9f8dfa0c825cec2c30d552e6e25484d884d73a5c1354b998952135a5cbc2dd05f52e5637087209727145c2c74b9183020e6a5c7c81d0af520562508815171b201425d4b8b8dc21e2a5c4c2c3073d2e1e3c38716970b06fc5924b83878216ca5bdc0ed09b505fe0bf809296ef03bc17d4783857a0e7a1acc35921121e0a5bac2bd0d592dce07782fc96a70ad41cc402f96a600bc1828df696e3118c248809296df03bc26b478b8caa1c823b8c5d5101e1dc2032c1750f1601925b6c41508320ebc7654b6ba0ea1f825b4c0a3012e02846854b63874e2d861f08b5fa38a01325aec46d09fa3a240bf856696b713a44268ef502152d662d0864696af15140ac4b55804a0f848e2804a806300c403d4b53805e35fa5a8c0d3021d2d3e0698122969b196c2224b478d0e17043374b45845643ca5a1c2c9059e1a7411a4a2b94560b322c2c0b50b092d06066814302452cfe0e481cb05be0be259ec09d0056108c0344b3b8e0e) (ReplayFast.packedGroup 6 0xf148f552538a1e1444236856aa4a30ccc477457b90b215ea927c4690829493625786daa497117c20a5249871a41fa151c2a31afd491e408853ca48b037c17c52438ab2452242cc82110b1490623c8ad0a47f48cc91ec03d02ad48ee1518690a473199434852378cc61bbc394523588d2104a919c15302ae02b403e52318a3e2462917cf030a1547de52690dd149143ae83b8920866f0cdc19c88b0a1c70cd44614359a3ee0d6256acad521d6438a56acacb15c2146c56a522d87e217ea915c8b3123624843078f50a447488c223522982220c72913c479148d48964f583651489488e2038498a443239428e88e28aa311e42a8521d815e0b3272ac53109a936e628e89169b6b36d472a85791b7136d62ba85731b6947de8fb921ca43f3c0c90351f7870a47dc19488fea43b47dc488521b82a6055c056818ca30f461c2224e83877e006a5f2c3af08252e3e1ff8be48aa315445c78e82a43315643768872a42f1994305868ea42b17f42fc921388de0fc229fc1190a7d484633186ed0e55483e33186370d661caa3b9c61f0ee548360d983691ddd109623c80630849482e1d78416a41318445745207821e1452902c65712b9480e1b98a78a40306cc0d889b0a3ff1f0c8fec6bb05e547ee37d85a50db547e60578078961b157c2a98b0ca3eb1b5436591f4a3ef0cdc19688eea3eb079c30051f38f8620a417985b923e30f0406f84da8b3f19a42cf8f7b185d2dd632c8b74a3df06cc51451ed85720a1a8f5cf571d773aec4164e9f8366288a4d4c1b3036226a2563c3c5158d16b62d68e9ea3d30f1452351e78942342a8f2c3c51749478e1b481b321594786056807899e3018c67851cf8a86473a8dcd1b9105945d628b9174a3bf156439451dd85860e628edc6fb0645457e8af82f2a3b30b0c35651d78916164a8eacf1f073d474e37b91c0a3a30db44f551cf8916163a8e6c48b0d51472e01d8080a3871b343864f8787763e1a8e0c6210e19167e2cf86690c6d3ace3018eb30d5146fe235809284d7018c13551bd807601ea3e2c7c505e546ee058807aa373202425f51b7877a16aa8d9c5331e5146be11c8031050d44b622f912ca337117c8cd51ad8a362b5a5d4cba9097d46a624f8b8c9fe30f147f851a7893e46961e28d0aa3471be42fb51a18ab221e28cfc46b0d05465e28d899aa32b154c83f50ad8b3a418a7b2c59d1ec91436856850ca3271bcc300516d812245b28c7c6f90c0146361b0896aa317184452851898dda157c83f51878832117c22348a582e622928c2c61115d5421e1ae908696f7151c1e68b7a908321044148f569ee706047b94b8f90262e3a8c1c0130399460615a8286a2fb12bc00d517b9f3614528bcc017002603e28bbc499017605524bac35d12e945d637c850aa2e707dc2ea5171901220b28b7c4310e4145b612b8019083145a628f8940a2cf147c56f51658daa1b2428551638cca182c7a8515f8d7a12ea8aec0bb093145663088690a2af11ac33f5155891a12140495151970e05028a6c59b0c0a35d240ac8150a75452e5d484bca2931bac3328728a28b154c43c51438de617da8a0c6630cd22b9289fc70d0e261bd42954b158cc619a458a4a758cc619a453a453b894214ea89dc4b10db544e60c28592960f157c583513781960c8a899c4b1021a2e82898c04307a944be05490b6a25b11ac356512782fa024a892c339117d448e15d8286a24320244388f48a22f185c574511187e21802887c5171e5944363318f50a21703845c651099036223439551058cca30ba881c74710d23d22880c36112ed43ee5d785b4a1ef21a438450f386ce25aa878c2bd073143be0088256a1db095c00a8122a1d7147c28c8ad8a1cf146448b50e39266147449448d981c2226a1acc8ed11b60cc446c413f85ae0d6409f497586c225d286ec51f11d93f3e0518fce9ee715147b940e38406038a186c0a30619234e06588d2a037026c80d4bcf8c0a2f3a802c6eb200926ae05189aa9fc30a347f050db8e32091202cc20300b13e5e1468f9697e302a45f84c0f8146303a7dec0a51f792d6e0b58b5a968f116c5a341458516051286cc0b710c5090e051824290c30284430413d86c204f25f2c66317c93d8636f8f60836f008c0db492388b6248a60ec607183930ae05e8c2a968b02f45a250d782d2452a033c09d00cd216e053885a90af029442b50a9852a42a286ac01f21a9419e0219066989b152c62650d38c0a2f4a774c11b1dd140d62ed9034a19b010c1e950cb8b9e1cf24bec46d12f9431e23c857a9eab06047aa50b3853a0e7a5d9c71f176542be2948f2ca15b3ca47cd50ab8c3e37ea699c6091a65429600a800f039942860cb81eca13f0c14845509b8dae17f2609cc130c914266050873c81870c1410180c3004242640818089010621b40ee50998042080c3bf8ef31f061d540ee80850091425e36c8322a12708747ae509184b6071a39ecb610e79422e0c881f703ad3dd60ca8f74a10f0d6c46d5085878a306a841c0e111b942062a084d6924b24941e289308c2f19943318ae28c1b18343058617139d18364ea860d15cd41de4809075866e23724e3c3c5138d2bce58083c515e541ce302861115cd41c67838690a0d7023404581d71f2b3e5408440ab83220a5c0eb4031815600c2834c0331d99419e115826f20cb06640e550618b4a)))) (q (q (ReplayFast.packedGroup 6 0x127c28d912109754e46308938f9e7a1acc831538d81de3cda9c5c6e70cd21ca29c4c1ab16494b0696088d69ba71b846e953878e2a194c4ae4f098cca2f4c9b8882706de21447844f078d1e3c1c2d949b786024d144db833ea70b1b347805383a69a2ee29c0c30126e14dfe0f2831ca6fb16842fc537b8cbe3d429bcd12d0ce6191a9bbc6730c914a0e227816d25054dd61b781d3063d4dce407888ca69b0dbc9a65371a20a41e4869536f8152113c7b646398b3a1ffc40d86390b694a5e33186e507360dbc5dc888d0e924a5a917cee7245d4db60219310a16718448598baca1330a2c84c42f1904e1d4c3a385bb05e212f2285ceb108c2142a5b3c0a916cd4dae2f38eb496570c145955369889a138c51d5367816e0482868c45321a1069e129824d034e191a9b2c6430cfd2a0e32b8a82a6c702840265361812e007c43a535f88b606443a1535d85ae0d741aa535b8c5e19f254cc09f15314d661ca8236a6af038425f5355a1a60db477653538b321b5c1ec85b49f3b1b5c36483228e67008c3998f9c8e971d2c384535189d226aa31cc639035608ec140534f8cb20af4355534d853a0e629a5c1a504ad4d262f981eaa68f3cdc0e643fd83220ff40554bcf8dd62f3a86dc71d21b52fc61478bf0828b0c140a245278dea149a6e7c6511b9d183e03b860ea33b190c8ce4c2381960442540c019184511061378a80887f110438f843ea68b0c0405551c9851a28f48038f968e87173c3a18fd2a0b31e843aa9058935726ac7798843001200048e4534386b62ea29a0c2b9037e08e299fc2bb0125149e2938710a67b06fc780533b823a14f299cc0bd073d4cde17082f8a66b06ac2dd533386c21d1a998c1730af945a68b4892e8ac315847a4532f91c20ce445b4f318aa63cc2891c06b22454cb6239918f0ad14cae086851126534c0c2875327a5c64bc28d1c3ef0cea468a992c6cb0d9a0372716c181171136ce6d98e2d072236da991cfab00514c8636b86c906414c7e0f081a8961f1b94587531d8be21b6a98dc18116ad4c6637d85fca5cb05f41cf52d185864b940be8b88a4a319c412b524d82b205540668c0aa2770b9409550e3895e0efa46dc6fd24990cde87188db066e4b42589ccf71625387692888b09ba70b745fe4269848209a21a8c6c106a210026e7c6710c91343637c913a9a133eb43574cff99fe387468682631ba533fe67f825b04ce342267fccff04be373a95ec4630ad948b695e922ca62f197c1b78f50a62b024416443519eee0d4412f866ca62715ac79450cfa19e0552988c3af00354c3e15e828693430d744d0530d8c660922985c3bb08214c2626d93078db20be2982c25b14012eae2458baa91b70cdc46d530388da0fca980c4e910f53d7e16e8f5ea5ff33047138e3f10c2384a756cead164e1aba97ec9c91782273297dca891516147c54752e58d624b9435552f98df64b8c36d52dd86e24b7297bc3ad25d536e66dc891895630dc455852f586464bce06b86daa5e31bf489d52ef849a1932976c0e500354bae16f82e100354b8e17192e2a5d33eb435652e789f613c436d52e588ca1252971c2e500354b862318494a5bf1a0c3574cb998e213a465c5231a462245296ec37715094b0e9618910a5b71bf425882e50db54b662a48e870036039c26b52d78e5e30bc2a98b169d7301dc75c52d59e521bf4969c6d9063d36ce1c5838d1b6524d62a9855f1269439e8738914a1c723b48718910a5a30cec45652cf922223fc19788c2915f0cc419d88ae983f307c10d8217040a323a966c6f715c94b2e2a2895ca593033c06886da95cb0b9418f460f8a962d32306c60d13a62b943078aeca1ab330c86a8d169b070ddc6c152c786e244125d1c65517454b1624c8446a5872a8c28d890696db3b6c5b684071dcd4b06508851b142546b68d68acea57f0f2c00d52bd8df217e295dc32d11e14ae60878510a56f151439052b5886e165a587c6ed0dd62c3a959ca39036629da958c43b02ad4abe47681b311ad4ab63668f2ca55706cc52d52a9875a0fd2953c59d0c6d4a9630a861113a53ace372886911123acc38452a3a4fe3c02950c4af1f1a0efa60ac663182a3d2294fc3c515914a761e28912a53719743905299947e06cc53d49398abe24e2923d2471e713b863a98ee0a52f42cc3485295812215ba1b9c373252741ec8824e918c0a19841304817902e3a4290fd24f243d4a463468beaa51f1be436d90618b464182946d1fb00354a2e1e584daa513010c1e992878032072a942c6bd0a794a0606f92808f271f7c3c95283851a02a47b652818782137293fc1bb0386006a93ec657088d42161e291b9210949ee331861304c149e62578bfc84c309843a38f39215a21443f7869104b618e2132c1c305f509861328851104e20fc74a82610c7121064208638a4ef1c2474d8e94a4eb0f14561518986de4622539c5250e211cb637684a50abe29cc39652738a9e41fa938c11902a52f165e2872ca4df198c309872924db41e474a45198a323fc2935c54b240949a62cd885c9ef718e47bd872ea1f7088438642658b3a1a4412e826521f618e2933c6630c713b5e1188ed70471442688486398b3a18e2932c1110645498e7768f56a4c306bc456525f9e0e1a4a92ec4bd22e23d5a92dc3691191496643f83d2a4af2cbc1fc5255878a12e48b885baa3d7) (q (ReplayFast.packedGroup 6 0x109c1f090470ff6120c2b8895e884f0e84773425d874e337c1d18cdb000a05c4673828f0d1602a4226917f216e1f7c3ea841b04ba19bc2de85cf19a6109c7448ce4884f02a4345828f10b6333c3b28c49186e3f7c1bac20b19a109761d383a3075602a422684270fe21fcc3f7879f0c7609741ad82ae82e33e5c0b8821717e105c610b8f970b820a3c34580a9089a0ab41b2817106ea0f820b8c68b051e02a47cb82ad06ca1704226817107ca0dd63f390470f9a1fec828861909060dd42ae907c82e31a2c14780a91f2e0ab41b2844d02e21fec82884830ab61bb41ba907e82e30e8c66d800b000a1a2c14780a91f2e0ab41b282590b82113484a90a3105601340ec86191892334c01b944919a2096c66a904f0c5e2d1c3ea87eb22fe1fdc24181710ab6147443c5449843e14e27cbc5c1051e1a2c054844d0f721ed43df90470fd61f7c5fa83e5168e2d9c24183a1074e1564317841b19be48d46724a2199ae0a3c34581f30152172c6739449200e0ac47cb8a2119b151263f3875717ea001402645cb851e02a40f9907b19a61a2c226822119a2008c026874f0eae1d643f590070fbe0ab4158848304b20d9412d838b19aa413c317866f1fbe172c2ae907ea6bf07cc113822d19a64d7c6685447856251161c88ccea8873aac6245441869a50fe0fb8cd0a76719bc0fb93b3108d50f6343868919c210e466b543b8b9e0e8c22d83e6a87314146f5c72719c9300e60185148bbb17746f55437a4622482a1acf011e6e50ce01f80f4a5af1cac37292d693f30d7c16c89f8a827196415c9412a86313dc27786daa85f13f42818f429adb50bc0f74cef813e05d2675cceb04c6096c6774ceb99d6097c6b6542fa07608e2a16c5090db550ae9718b9ea853233444980e11189357e2f98c2c884350a46af842119c150a6211841d19bd509e1468fde9f93028c7e49396a84b11bc9a485f300320fe27f4c15d09c60422692c44d0af2120a04bc0971a491fe620e93970c663fa43fc50a985fe42a2a11c41b079d4e5e20e9396a843311c6218284a83f0ebc1ea537d8ce24df2a0ec00907bd506e1b888eea833036409149a9935226ea752c36506ce258a751c0b514592e1e23c857e827b2e1c09e4d3984c6097c69c4d918cb63a92697c6cd0dae17da690c1e5046d33ee37b871099f33a8c690413599f2364409a8d2e98ab161c3584c53826a33ea627cc532832313c12d8c54a833097c1318c84a1371b3484d4bbf977e1c32824ccd10b62336a650cc8d0c66327a641c09d2091314e6298c8304ce3282a0bc65912b95056057807aa82706fc1405411988e40d4324540f8c021da4323540d8aee05840bd540b928a11e449352a787f64a9a52dca5b14c54ed69da88f0a8131024323540783ca188aa02c6010c453a6e74d90d294b70f1452d4f71841e3dc2a01c6010c51500634186aca237446c15849f1832207e40ed49bf937e06bc4f853ff835e27b29fec339116510be19c88ba816310bc058845f092d4fee17682ef1df94fe60c08590a38b471402753f783e208c29fac59b1ae94fce308891ea7e3147c49f53ef960a181458053ed821e00540f84f6b81523daa9f5c6ef06ee0d8467e526da4da2ee29f4c6550b4219229f3c547270d4f9615b828680d701ac1434639853a18e2599c6df16654f8e3008f9f061e1b6a9f0c1af1d294f7e1dd8418a7bb4b2400d53db8dbe0c8c97a8f61022109a61af8268a7b32e9487b49678022259a9ebc03901014c9e993801aa7ab11c42e3525f841e085492f85baa7a711c42348b58a7a3028410c868d1bf94f3e38f8154a79b1c7c14153cb9d5e150429193c9808213529e3c4710cfd373e2d08dcea78b152426d4f138c0a19943758f12965b122c59653c38ce22d629e0c30125a533d609b812f19e94b4e14b81dca41f1b2c96950cb8b8a241a83dc45b219537ce04b804c9baf057c053917e90371e7c40d907b241d0fde23083f69b9b373410b8211040a371a6e6cdcd03ee08246f94dcd9bae07f46e653bf83ca08ca9dec6210e2534c62c780bb0b21348e6698d23026234c23a1ccdb19a6337422d819107461d0a9ddc21900a1416636f8bbc9a5307fc82c40fd81fa05bc2a08d2900c2226c07393af82560552859d2c901e53a262348fa89a5303f4030931b11352a660ad8a989a3b17840f548fb84be0a2415441a5834a093209dc127073903f609d88fb01fa10dc38c854102de13442c884630dbe0e7c54b80bd092d03f62a093af026204ec09686df01fa0e74390413b826e4ebc2a086df08061c8447d816f08ea04ec21b8d1d1a521964859891e9a53244c03188ca9a3b3abc47d8137026204b42a089210a523cd426b811507623a247538d291a3a34ac271891697cb117c5f248fb82de15042cb852911f624829d8c00f27614ee616c8354a76f0cb447548fb82de15042c9854f027623ec83e53b5865a23729d9d0a31fa93dae1478f6b17e14ec600b83d2a75f05bc51680b5073d43160ae90c5020537f614482b09bcb37943198dfca75b02dc02e53ab8caa4b2a9d4c19f03d14e9e05a82d0a74b034c08853a388ce0ed41fc53a1839214e49cfc2dd007e0be2483d05d0b9a0f82450c90702e622829cecf4704614e6e32c8280a733032c0894fed81423fb40265397889611fa9cac043039d470e8e18f00a727168c1f685fca243) (ReplayFast.packedGroup 6 0x51ae144825b110e44722cac4df09d216527f4c16b02ce3fa2a34cb4b1692005406c94690db64bc437c81f0a8d3030400b801509be17ac0f882ff020e1e048728b2719ba44cc76e8fad0c7e434466f514f9f623f5c8a782ff062a45b60848ccaa29f3a3c7428cdd0b7a0f92876cce30c061c4438388c29e571414672497d889e453a11fd04107062d2c5a4830f062e2cbc36d85ed2605017e820846d012602545a58b4900be335c05a8c49047e140e02c8cd2847f3a7415b93a9188e1bec18785ed0db5017e820846d01262d2c5a4805f19be1da48b6850302561914795405fa8d241042368093012a2d2c5a4844b22fe017c11f8ce312fa13cc66d8c1907e20e9420280190c5e095a11fc095089626443c78579047e05ec0968385024643b41bd800f002e168497c5469976a4c0c5f68cdf002e338c091812d047d427e26f829928d651a42e18ce70ece427c668546b8f423bcc1828108a8d30a6418281dca87f001c0ec502383e602dc811943ea8cf00d4a1f54658bce2fcc1f954638b7a1714340869d19cd518617f83150f36332a7d3c2931f4e04b41a7945f82463332a2ec29320a143d614590f519ad516e2c0856c97ff21fc5ff542796962d247d7804919a200740cb8025003621fc66d541d9dba33a29f6c15d02b6332c66684f5274928b6053816f089640ac66b8d1d145a1fec828816102ba056c6728ccb199a034c9f68d2521d2338a9f6c68b19d22d3c5ab900c945b112c1d3904707c216f40538d1d27da33940b0857710461fdc42d8a2d0d0a1a2c048868119d14fb668e844b074e411c1f085bd21a2137c851816f27da057c0ae815b19b2332c6668bef05fe0c5466985cf03fa075c81b8ce9031e33544f4824d0f060dfa9f6d3ed1e1633429f6cd1d0896029c41187b5074e411c1f085bd072208247b582b119d21a144f44d1d85120a2c1478cd519a633a40cf82271a3905e60fa819105161134054809108e211ac6728cdf02f2333c0b0857710461fdc516506b872205ea516c44d08fa28b460c4179889a05e43f390471f0641440eb816b02ce0bfc7f4cccb16a233320bcc3a702f20f842e28ce69d53335c054820b004601343a78fb11f723aa4669828b03223e5c0eb8ce905fe11c42358ce519be30cc868816b02ce137c6658bef19993aa666b80a90416008c02687590fbe1d5c803874f1f62112475485bd1fd233a4238846b19ca337c86884df09d2332c9f693a5062a333466c8165284d3fa666b820b01520a3c510868b188e0ab412d8cd49d531124054919119be11ac674868b084f109c24149b1842618c60118b628b2b045c6654347832e33441a3852196922d2c008801903460684290819f0356024405980b7016a335c13f819f19aa096c6718ce1199e15e400c8b4b16920fc41f9942f0bce1654673820d13611486a1883f101220152270c197043e07aa041c20920d6334c04184e1011a0a241478cd519d243441f28cdf0b7a190c8cf40838fca439477987591fd2041c0848ccf0002020c0b5804919ca3124059863126ce3b74673852119c113868358cd309c231240508faf0e9e3f5c08381090012022c1ef44e19d5211340548be7199e18c42708ce69d53338475489e188b227846724ea99476336c8688ea919bd41ae14583050322422c83587a10f4a3bcc872941d020d18c62ad8ce90166178411386308ab74d7c2ad8cd6a6bf08bc81f455b816628b466d83a326be3aac02a855b19c14d7e0598a2d19b64d7c01a8cd128b2334c113805ca8b307d4a1d85cf0fce3e0c7ea5457a056335a9afc0b309be4d7c6659459145a0e8c66d535f89d2515c672902b08c6335c9af8ce0a8b302cc088800f1d560154670855b045e335a0bcc3a708a643441f0817919d2173c6698227207d05e60bc9020a8af137c27184e919c630d4672417989be11c467284e9199605e4088545581460132290c76519d205c466b834d209113862908cdb074613845bcc0352091148601b84e1074e337c290846b2041148601b85170c0611341ed8ce902e2170466b87070a420f9426f84e31996045402d8cfb044617ec4a545218d0e170405987e70f9a2de459d44e189c233a40b885c117ea1a1c66b87e70f9a2cec0f982050422334c6689093032e4d1a270c0b3089a14841ef84e10f633b7467245218166024c3f287b108e2339427085730e0e14829efc0a90d1a120a9afc76519b60e8c0b88ce70ab640fa2e5c76519b5156e9af85cb1891109e22d883b23220f9412e8cdf0ab6109c67253b38436013a3d7c29504921ebc3375251a7be190c6748ce508ba0b44164826f24a23344669862f05321a149d953dfa7be11ac2348ce919ca0dfca29c72719b149461688c471842067c9288ce9207a024c1bf93d31bd63362a28c79b1999513e17f8395199e41040ae8c010205513627a856ca89708040fa81ff19ce3344624912b0ece3382a24c5cf08b6411c85183e100163f4a895c17119ce3e5c7858c48a16f3be40ee4f9781520a640ff907a9d13336c5f2c42b17c9211e0528161108d2786226936719c1211e34485c3040220ae145912b17d6063c0ca82590fe7093466a47f18cde106c31784128fd7157424147d5889627820a2c145199518ee5a58b490e41109e2268427108e1fac82387f707c22d9c1d1841b1d12336a213c28f0d1602a4226866f0c5e))) (q (q (ReplayFast.packedGroup 6 0x44766748cdf076a414a5a2c26f16891a7e34f8498a07302940509021999e155462445b18b62339280cc28904b63ef24d8c28f136140460508fae8ecb02841c5828d223a096412d87649f0b14c46714f4f9de61d540284ef9842e335a76ac45b19d1375e3c090e514f92fce77a810896f3150426d4a7d89d20f924ffcfd728a11fae624821919b20e3c146809f0fd63344011911d04b2096c66a819f1d1e3a141288cdd0b7a190c5b18cde937709bc16649b18d120ac2477d2f107e11fae0b78cd92126335c1cb838f060623ba3eac299040e1124236846108ce33946708cdf01461fac3ea41018b8247141f2400d832e078c66589a909d2339426f85bd252a334466584e919ca063c008809308c611a46708cdf001a0154624400d874e008c8c882430fc2040400649a9833e33540cb8cd109be006414a8ce90f6e3b7467284e919ba17cc3ddc46f07f11ede14a8ce90512335c0c990448f63023404283a70f6e16f40f78e8503e240ec0f98cd5002a3344144802319ae01343a78fb107be137c08b8ccb09d241143d847b7810a1edc66b9093136233423dbc3a7011a0f848728759010a4eea3cac08d010a180c05e80930872119422f8cdd19d2337c2e083a70e4e40cc6244787817a42ea393c0b5044601545bc8ce68e07310c2dfc20f19a10eae226802328aa1d643ef874f1f62028c1d58ce90d0e17042418c0f2322337c234855919c90eae01194550e9e3ec4235847119be339486884e909be332c9d2853719990ea6051940c8423088c1138cd702e2339a0e3c1c70aaa333c0ae821119a61c9c0c88fd32116076c674828b08ca518c66b42118aaa333c0ae82110446089c66b8ce707224d9c67284e902121dfc3c087b721ca0d0c19e870305d20bac1d585bf07520f7a1d5c3e707560ea2108c0b70aaa333c0ae8f4f00aa4d9c66d801119ca0e8c0f584e90b7a1e1a0e3c1c719b21554667815d03e608440fb820919ce334c66b8585016a1e5402a8cdb13c20bfc00883a303d616f43bb8ce126ce33942748787a03204223bbd035062e2d2c5a4830f0db6161466d83a305fe278405a8555199e05745168cdf07c21f947798109289e13a49d382c919ca11a415f41c78aaa333c0ae81c719c21134053877719a61e1c0f982110412339c66b8585016a015466d8011074607ac2de85e107c233a4872829b1bad1e1e2aa8ccf02ba1134053877719a60c0c1c683db0f0e1f943dd901328ba33540cf8991051a0a6c66b8ce9044607ac2f882570b7a17847f1903919bd1eee2aa8ccf02ba04242748ce513220a3414d8cd719d202d476e47878aaa333c053815d1de61e3c3d4879b02ea0cf41b587868eef0c0c0c881f7052e3e120e3c3030aaa333c0ae81c719a606440fb829703ae1c9e3d08ef30212137c2748ce50b024af20e3c555199e0dbc3938cdb1e9e07cc1118cd7072e1ddc0528303071a06ac0ae825904fe071c11d87b90f76404c3e5878f0f360cf40ba813f85d604fa3bbc38d260a1d9674e8cd48e4f02dc1818555199e0e341b781ab02ba1c9c5cb8bf3044e1ddc66b8397051a335c10489bb035626a40d9827f2022311c22d85e119d11c9e2aa8795072e29f22e5c3031995020e27180828b631c9c674455b9df240da2aac7650aaa339c85f90488aab155466e855b19d216c4669903f045a08bc66889ff19ad16c60598ed500aa087c1138cd119ce16c42e54ed5806a00dc76a82272092339a76ac01103d62de467385e70bc233742ad8ce896f300dc5bc49e393c604222aac55520412fce2d88ce693ff02cc85e8ce102f2024a2aac55519a6089c2f38bf28aab119c230846d089202cc1c48ce90aaa4d7c66b4555853202cc7608cd10322074c66f8ce519c207f4054868b0eca30644ff81d70f4a428c3ef90510aaa3b52a37c5c50b863374979c38919d127fe17f80b319a60c144ff8cca800f05a41859051211a428c00381dea25f1a2c8974bef82ba057c219cccb08570c5466c41938be633742f08ce7012a02440c98c49016e02cc3ed8ce1199e335c226868d0512096c1068beb055a05843df8ce50fbe4fb46928ce2832706ac2f98cdd0bc2339c2de80950122008c109804d16c61d3c3ab8cdf0f4e064c8038cd70512096c5fb82ad0c5e412434683af19c210ac2094193817a33840c9844d08a233742f98ce8832702e466780bd19c202540488fd71f62008c2de8b4b1692064c66e8c0f1076515426f80090eaa1e3c5f7808905260a5466c8ce90bd617c488c8ccb09d2040c67282ff070215b41c28432a2330c5408b8f2b81aa4bca5f7c85f1046332c0ad815f199a336418a8bee832702e466780bd19c2025404880230be633a414a885f1046515466581611e5616f40d5874f1f72064c66985e719ce4464824419383260a440fc81d8a08b02d462480230172333c05e8ce1012a0574a378cd3208a112c226947119be33740f581f1274607cc17f84df0092093c0845045812a02d462480b9199e51bc669815d004602445a58b49208a3374a3981eb03e207cc17f804910be1d3c1498fd719b20424187831709be495a822c0b9199e02d4624815d017a338404a8091135613a488a84df19ca1d3c3ac88230fbe0a5467489e90d0a41142b65473803202441f9547196962d24225844d089e337c66e8ce5285e4e8aa37c15d05220162a36c10f1995) (ReplayFast.packedGroup 6 0x170481950e1a84a2d62318ccdd03e207a484985bd03e61c0c668863118911dde1478cd70536336432f829319ba3eac00a877703e207a484981f30e0608946688c4919ce1e541c08ce105820eac049477783260a5466a8645051e335c14d8cd90cbe0a4c66e8fab011a022404280c1002a2d2c5a482ff05ca0c5418b86db1996036c666944d0b7a07942fb90e118923f9c3bb8ce0a1c32d540818cdb1de6419c3aa90e0a89b07ac62181f3044633446248341804621d2149c1931f562d2c5a4829319be23bc674829b06823362477c017002a30242f9863f05ca513a1a0c29319be119c0498fab002a0a3c66b834103d20b041c043418526337c2338193052a3354322801716962d2417288ee8527064c7d58089010a030400a83fb289a0bfc172829319b20c54665945119d20a541478cd519ae0934613865519a2191c5ac903503d61c9c0f98c4900460d02a28cccb002e17cc3dd84b128d20372149c2e503263eac00b8b4b16920a6c1498ce919aa17cc320944fa5e21eeaa26c3fb03263eac00a81f1181216845ac864f284b195412641939f56064c67482951842335286bccdd214f11b42338ef599ca14dc66f410b9dea042a0c9cfab018200540c9846f08e211ac66e8ce519be429c0f882ff21ae332c2748fdb1deb3bd486850d7802a3eac85381f116962d2406b831b062a33649a590d6a14f064c2de846b19be11c4672846f19ba3eac060801504ae33541498cd90706429c17f941d96b6332a0c9cfab011a021400b800f002a2d2c5a4809304ae3354144829319ae33643ed8c49281a16f42f085eb0be6064c6738cdd19a2424c17f92f9062a40cc10d80db1996001443a8ccca81b19f416281eaa63b17ac98e50f58a6e43162b78ce49f57334c1458cd71f560a5c66c80930522335400a824d05760dfa7d5ccd31ff233841488cd50516335c14b8cd9053233a404280c1002a2d2c5a4847119ca0e0c7d5837f04ae0bfc1728ccf070a19042bb92f5063243146654ff9853233a423290f48c2f137c2b98ce309f2434466e41a388d618fc20c41a1a81a2d2c5a4942f19ca06840d1943119c6067c00c83f319d2335414a80a708ce193c2b1c57308a2185c24185631ff1503600c83f4a6c705844be47d58b860a6410381d90f4a1f7c3ea4fc78c663352209c01528da114405385bd00323f1c9b18cd3033e179c66a8ce7052a1a1c51e88230f9e1fdc337862f0c66337c2338413083611fa9b1cfc705321144053818f20a2428c18281de9f8f05ac0ae8ce5199e11b42e3432788a2116c670815f88723372004c02303e6029c1128ce7064e0134049874f0eaa02e416282c11f623f5c3c7815f199604fc004940d0d01057e66780a71f8e33640af838d07520c340bd8ce519c615c4a2650d7852633527e3c315070104fe667815d21ae040c7e38cd8818f05a484a80a728ba33543a78fb1001200040638823052e0a346698cd726c63124a068c4718863a140f9822519a2339c19382ff012604fc05c8cce864f11bc1d58cdc827f1d543d4838d064e04fc19e540d8b7a17cc41d8cdca6c7088c62385e10e4d44560b480a725a64c343a790951f623f5c084810309be002488a8ce9284a3374226883b28ba16f46238cd4a61b029c02552d382d2029c00280010046040c66887812026310c87285bd107633742f98ce9222b114414d9050956b029c55a511383fe4d8a854c46f0fb51d0e0538cd319ba06447e987a50fbe155466787431a4a1a2c3438cd70b0a339a7f3c0bd1fcd427e04f804a8e0708bc11185fa86f3029c22d829506f205b40b08cd9199e090c2e3870303e641ec6698225043a410667383ab19a11c0e5a58b4920050de6053845b052a208c3a783792082173c6698c4319a2008c381804ca0830a5422d8379014e28f47c1917f21ca412c53e83e51996137c3818cd3215204521bcc0a722fe43942de904b14fa0f940f98ccb09be044408a820f19a23cdc8524243870a029c1ca8ccf02c23e941d4411f844a0b3412c865f206a0f6c5a58b4908d2092466f91910fc23f4484f85e52226335414a824306f2047c66c8ccd20824f8a889c46919be46448728759014e09bc870d11519a1427e62381eb1f2b33540c787ab852a4c32124c0a70b7a3e54624909f19a608946218c47012607ac1668cd119aa11c4234818f04b2008c6748cdf052a18cc12487ab212a444a84fc5cf28393e562aa8ccf145a337c23487da93c711a404944fd84b62faa0fdc3971389017e02f83b5075a336ca06843f0842244a02fc46d0aaa333c98183f109e614146718ccb00be334c2f985e719d2339c27e81fb213e33820fdc45103f513f6147887a83f7057405385790d0e438202fc46d07e2141466584fd09be4c0c2de8555199e2d2c5a4940d19c2278c05381fb19ce17642ef8ce90532001c02f8cd928ce4be41c141fb93c65034670846d0aaa333c0fd805f051621ee3ed8cd680bf4c0c2de846d07e2137c2828ccb02ba3e5466c80a7226a21ec66a805f1999278ea068ce10aaa333c23683f10a0a332c0ae84df260616f4046845119d2414c67381fb060a278a7cac30b1f2a4b4a0fdc1fb040233441a68cd6a81b11b484fc0b70125408e2aa8ccf19960574811909ea74f414c673535f80a21d3c7eb89aea04313e466540a78146029c810530584061cf28e2c7232091)) (q (ReplayFast.packedGroup 6 0x3565498ce081a7034c666801704a2141c66e80d502ce261c67240d584a2024c06a8ccf1822045467485c719ae1a2c2288585012a064c66980d71055035608a8ce90636035206bc50719ba094400b906e81ab034c666815b04a2141c66e801720de064c669808304a2024c04a8a3d0f9e141c66e81a319be0454674858501ae035400b8b4b169244d466a84190c5e191433786db287a142467385e307f1141e08a8ce90b0a094404980950326334c0698ccd0106173c22d8507199e056c4834507812a0c662aa907b1891068e0698ccd01aa068c66e83191e1e1dda18cc25101a643d466641a3822a33a40c98cd30b9e1de208ac58504a2024c04a811519b2064c66980d3199a035c06a8083002e2d2c5a487d10bd20c640d186db0c820e0c66a82ff206e428c818431984a22d245a580d301aa035c08a8cd90fa20c6466f8ccd0a6e141c67245e996922d2c06a80d7022a33643e8831919be16f42f4877919b90c6631f83190db51f4612880d701aa005c5a58b490d0616f42f48cdd0ef2106466f47798b0a094404980950326334c0698ccd0106114c483815b199e155439e8c488b0b09440c98cd301ae035400b8b4b16921eec67385851de233722c2c2510326334c2c28ce92896335c3ed87028b0b035406b825116962d240c98cd30f76339c2ee86810d3a07f466b431986320e0a128c19319a6034c66682510ef233742c287d08ef3034c8538ccc8e07080c624425181a6333486b877919c2064c669870304a233540698ccd16121f463e88ce89613065422480d3199a020c7e985cf0f4a44d48728167107633941d387f388d2337a3bcc70304a2335422480910326334c0698ccd0106118485d846319ba33a467285cf20a91c0e069877919991616a258cd70406510462442518892064c66980d3199a020c128816702b63394667847108da15546748cdd1892173c98242518892024408a8cd90326334c0698ccd01062d2c5a48a3d20a23e0c3e790470fa233a4381846708d2117c66e8ce519c2173c41d800b07463f4c66d81f32896335c128862f168e19bc67386850b0a0b441218c4884a3005c00a8251082e196c8b7470381a6333404184490326334c3e88ce920a2411c66f853719ca11b42318cdd19c2173c8c8411581a6333408a87030fa311c42358ef48e0704540698ccd01ae035400a8b4b16920d3c66a82570e06190c77a47bb8402081c66b87db18911c0e12b86410db6141e283856e83472d2c5a4870319ca116422a8cdd19be1eec0d1942c8e072d2c5a4870319ba113467087d108a6337a3e8c681091e12447b486db0a0e15b2381c5050f7516c604a80a702cb024c2328ce0822b33a408a8095014e375c049411599d2034c66681650326334c04181150b6228f48288f83208e1c0c26f943919ba173c1f3800b18511c0e6f5819319a6034c666808302ca16c451e8f83002e2c2466e85cf06021f44845944b0406334466b834d189116c606a80d308ba116c22b8ce519ba337c78793a2822b16c437c86fb022916c60698ccd01ae035400a8b4b16921b6c2d082570e050c6e06a80d3002e1174228845b19ca338466e8f0f1d4d064e0698ccd01ae03545a58b4903260c6c18a86db19b216c42d08c210e070d3c66a45b183260c5466c8703012a029c0498ce108ca118c2d84703802a07ac3818cdd01a633340c9831519b2035406b8b4b16920c6c36d87f319d200541a78cd50c82095a3f9c1f302ca020c00a845b147a401c3f68ce11bae024c60880bd199e335c7de8259069e1fca6ebcce108c637aa3f6c45b03e608446248a21044a412c2e08ce68e07064c18a8cd901aa035c5a58b4906361b6c08680170bda1eec1fc8ce908da37aa0c9c0d701aa00545a58b4903e2064c66e86318bda17d436d419396922d2c06b80d5002a07c498e8ce903d2034c666808307b6064c1498c490ef21c0c0b38ce508d2118c66f8ce10c6228823bcc0a719c2117c2318ef48eef14dc672470396922d2c98e8293189233a422d81f30b7a412a149cce908b60f6c0f985550e06089c6678cd719ce056c1c880a5147a401c4d8419396922d2c06b80d5002a07c498e8ce903d2024c0c98c49042202dc6704193812602545a48b4b01ae035400a81f1263a33a422d81e903e616f40698ccd0106412c049815b199e30442e38a20810700545a58b491f561ddc674808303e2064c66580d501ae4c720c9c1930eee33a400a8fab010607c433b80930bc2339c33881e90526337404480c10ef21e04082d015020a339426f84e30ada338c2c18581017e0b0409f4781844602dc66b8ce10d1a247a3bcc1930eee33a400a8fab010607c433b85bd05263374046878121ca29f41f28ce509be15ba0e3cce1017a02dc66b93bb1891020e3bb8ce9052633740c98fab011a03045a58b4905fe0b9404185bd0bd619dc98e92f101ae332c2b78ce51bae3f6a041c2e505fe1ddc674829319ba064c3178fab011a022404280c1002e003c00a8b4b169207ac0f990e119ae0a241468cd519b219043218315062e1b6c66f8ccb1d0e036c1d38ccd1e9e312410f8cd128c2020c3bc8ce30fda071c1ea8405183233827a7cf4f020543866218223044a33446248ce700121e546704777852633740c98fab011a021400a865f052a0a3c66a8cd70eee337c1d390e103d6088c1128c4919ce) (ReplayFast.packedGroup 6 0x5c86883df19be0e8c2088cdb086218ea06cc00719d20024669811519ca07cc06c8ccf0aaa4f5462481ff19ad036608a8ce50b0a036c0258cdd01a6332c00789ab01b1001e08a8ce50b0a036c0258cdd01a6332c007810719ae2a44670819303e6001c66789ab21863122003c19303e60454672810719ae036c0698ccb0012334c2c28083009633742e7800719b215542e3839501723124234931505a2248c0fc8cdf0d0a1f9c66887cf04de3f1c3374193822a33940258cdd0012334c2e7858501b6034c6658083020a057418c8cce820f012c66e800919a6173c08a8ce50b0a036c0698ccb0106512c082815d199e15547588c491f2e338206dc11519ca16140258cdd01a6332c2718ce309be0024669811519ca020c06d815d199e155431f8c4919d2080c83d40db81a6332c0048cd3060a034c0c98cca81b3016c6244009822a33940048ccd01b6034c66580d919d211c404994692529036606c85b1022a33942c2804b19ba034c66580c1002a190462489ab199e17342de83e50fca439477987590c8a07a417f81068c8b07cc02845cd8c8231240258cdd002a07ac0f98a211886089482085c681b316c408a8ce50b0a002466680db01b2034c6658083018200545a58b490b9a31242aa8ccf02ba1904674931d03e20bfc7f746418012333406d804b19ba005c007801516962d2410881e903d64be42ed8ce70e4e05c466b45cd809633740698ccb09c6338c26f85b1022a33942c28083018200542e6815d199e160c2b4463f88e230d22e6cfef22fe1d6c17f90e5000a07c42de883a8b6304546728585009633740698ccb19c23ac42318ccf02ba16c426f84e328b6338a2d8c0d30b9a332a2c2c095014e024c2318ce0822b002466680db01b2012c66e80d3199600545a58b4909d21614669811505fe07c40f4931d03e633a431f903919ae424c112822319a2339c6248023020104562c28cd301a6332c0b5804b19ba13a404180c1211a012c66e8015207216c408a8cd719d217042de8ce7044a07aa2c2c585009633743208ce90b9e034c665816b09d2020c0608115211919062d8863f81a6332c0b5804b19ba13a42e6c08301821fa2157c64304ad071e2e7944b020b41742e683e6801304140e38ce90012334c0698ccb02c6020c2d882af0fb6016462442af838e33a40698ccb02c6012c66e8083089211ac238917f19be339487283a721fd04160698ccb0012334c1828cd70012334c0258cdd01a6332c0828449089a27840498c11189220f4667410599ae40e408241c7809633740048cd30b9e034c66581c7060a04520e3c0d3199600246698305038d0a4e8c88cde838f012c66e845b020904560258cdd01a6332c0608095014e024c670846308be33945ad8cde8013012c66e80d31996030400a8009022a0254053903919c2335c04990bb152207c40f5845f19d2339417f822519be339c2e08b5a822b034c665816301060464004811513223bcc06080151ece07c208ac04b19ba034c00a844908b233940f8809305ca03742589294801304640258cdd01a60054157800903d20bfc17280dd096204142248459218904160698ccb02c6064a004c00919ae046415780d31996058c0258cdd01060414674863f0526116c1108c49104633443a78fae820b04546708119055e034c66581630096337406085e108ca339c04981c7016e1d3c7eb8104822b07940f9800919ae046408a82af01a6332c0b1804b19ba020c22687ed147a33a480385e119ce1a3444382b08013046415780d31996058c0258cdd010600543208ce10c8a07a484987ed044633446748009189119160698ccb02c6020c08c8115055e012c66e864119c211344c88ef328c1190608c82af009633740698ccb010602f4548809319ca112498042af8b7a012c66e80d31996030400a8095014e40e42d8809319c2335c31f846308be08940f48ce519be0bfc5ad411581a6046499280150c82339c08a9039055d04563208ce701a604649928015022a0abe66b822503d20b94190411581a6332c66c864119ce178467481150096337422d81630106030484684df09c6338c2748ce5002a0d3c66a824d1842096432a93d30096337422d80d31996058c0418371055e1a2c2b6858119c1190666c8119009633740698ccb0c0618fc2d88641089211340498ce11822071c05e80b7199e1d3c66b8fd70f360bfc3f5464181a6012c08c86030c7e16c46658163010603044c88ef3022a040a31fd3251a5e17dc36a80dc8097012c31f811519b118fe7d0804a8bd3024c2e5c46119c116160698305199514261c88f6a8a0f080c66942518d0a1a2c4f48ce883bf00940538fc908fe337c20d8f048097012c2368ce501a6332c224816b08c2338405381938182020c7f7404b801e012c67094430326142466b4193809610e4670404b802e0fcc2de83f10106029c2838ce500be3124284825119ae1dfc77981931f061d54669804b0006077a284c01707e2020c128877f1de63e0c3aa81a30636334a283c0a7002e0fc426f80d31996020c060816b089e42320d1d039220e4eec66d936b19cd064e00a8b4b1692068c0498439064e064c670431b83fe4274889425181a6332c06084df020d068e0698ccb0106030404980950172333c0ae8fee8327112c6748cdf0be623bca06411581a6172a06bc63107e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c12e815b0c6b04ac666425d84ba515a305c46b0fb516c6003811084bb15e468e8555199e097466e839109fb333c053800702221414672844f1f4509762aa8ccf145a337c27e8cdb075e11342bc8d1d014e16c412e882319d21fdc235847d083610422bcc555199e001c2bb85790eb516c62aa8ccf0722001c22685b1208e1ef22d8c0a70f1a05ea27ec44d1a3a029c00383a30222137c82e83de89e711344ab4211842215546678a2d19be1134815805d00b613dc66b80910022004c3f39047051e1a2c0f587cf0ff62d9c2de87f089cf33742aa8ccf09e6334c89585cf19a23f5485187b909cd13ce10884f30f72411c27bc44d1f8a016c66d8011074643f40f544f38aaa13ca215c555199e1134235847119be3394516857727be339a0bcccdd19a610ac668819102f233a47cb8fd31892428c2aa87b909e7333c273c39117e110ae14580a708920244003912b19d211ac2388cdf19ca0e9c2158907147a208c82885c51f061d3c8238ce707be165417f90c11d823122215c00702c205ac6678ccb0aaa041c62490d10fce43947c187590c8243020bcc29d02f23aa4624434b99d211ac66f847119ca0e9c0538449000e074c0cb819f19a2335414484ef09fa28f4828868d0f5a411c5fb83df07c218d42ca84e709ca13a43b88ccb069610aa277c3f91fd110ce66b868d207211bc2338ce919be10cc0cb819f19a2335410688f28867119c66f846d19ca11bc67484492072001c0f881eb03e60fe41288c490aaa142466743f982d605b42194251851e11248978fdf183200741d6801a83bf068c672844f014e2d2c5a48c4319a2008c1a7846f08ce33a466f81df19ce084c343804d1f921d3c3ac8cdb1fae1f7c1d684830ae6338c1fa84df09f213bc27b8ccb1e8605ac0f882ff0211077e11281a10e71068e236834f17da338c2368b4b1692335c27983f909be1414a178ccb03461d3c3ac8fd70fbe07ac0f981f105fe04240458093008e094467381df26d6336a279c01922a60eb466d8025076a337c23680a70b6201321a7c2b7012507ee5f7809f000e07ec66b838d1f4e0c9c1a78ce919c2155c186844d0896113c6718cdd19be33942f984f32745155e10d820f19ce33442f08c42869f02f47e641fb84760a740ba81f303f505d666a8cd70aae33641c78bef02de0bfc81c8007072e07ec0f2890b069e3334091812d02ea1e343c887cb200e182c1a1455785122fbc17f9039000e0c5418b830f1996409c1c8942708920bfc3a787551fae1e3c084817b09be15c42ab856d19c91de666b81e1042a40e43bc8cd9051a093412c913d1f791de61c8821517de0bfc81c8007062a0c5c1878ccb284e1d3c3aa8fd70f1e1e6c3bbccef204a3332305c5bd072240e46fe90190c16334461b8ce683f7335c1c8821502de0dbc0fd42b79886334400382b71d0a3354822946c856f310c66880230172333c05e8ce1012a2fbc15b820f19ce0124112909503d6311ca388cd528ba411421942b7817a338405c8ccf05fe310c6688095000e084c02887550f1e1ea415b8ccb062a33641c6886507521d6e6718727a1d2339215bcc4319a2411466a8c47033e0adc126404799ae086439387550f52180c02385170e0e35b417f88650716336418b871112411c9e04a866f19a2310c9dd8cd68cdf008c04a909f009a333c10580b919ad138e00384df09c6332c18a81168c8b07fc81c8f988c830bfc08745cd875a40e49ef848319ce1a2c8298ce88b631d643ef874f0fb2112c75a8cdb183200947e483a516ce1014342935b19d116168118cd28a27001c08743198f0e339c232869b217611d460880b71892144c6698cd7042a333c1c880070b0a335418c903716560bfca364585a17602dc232869b1892144c6698cd7042a1a042de85df19ba42642298cdf0c862fea289c5e10d010c660fe828b2072428c7dc87b90e9e0aa412d8cd10ece064e0288c48828b05146244115892e150c24c410185fe021c669820303b9021e18a9452800740e466b80a719c2021c0428095217610e406c8ce919ba1f9c2e08f83020e086c080801d0006008c0ec8cd119a6065c10e93472125041e003873a81b740e466b80a719c2036c5488ce481b7332c81c8cd7014e338421c8cdd01b21f948728ef30eb2405400093b281b302540538ce12072335c85d8ce90872024c66e845f17ea0e9c66f404f81b233740f585bd0746009406d8ce9064e2d541f080a7013e43946708ccf0eb20e540278b1d0436339a06dc5bd0bc2339c06d878719c1036e053844d206503660f4830f03d61bec2de800716962d249a48739165e18c46748ce70e4e0c9ca1e8c490872006c10d8ce1003a029c98687570eb21f343ef8b3b08fe338c20d80d919b6144c21040d989860f3a069c3951e45020e32a828680970444665400998920024669900d01fe11242c0915516e2338c4f485f30be2337422984e3122e337c98585108013021c045808d00b1001e00b804b19ba001c224845908a611346728cdf19c210448aa895e800f034c66580830182045467280db000e33a42388093001233846088a91199e407466b4009822a33942c280db01a6332c04180c10012333c0ae87e88013036408a8ce50b0a155462489ad009633740048cd3000e33a408a8ce527aa335c06c8555189242642e28ce70b7a036c4f4869508e2) (q (ReplayFast.packedGroup 6 0x29c237846b19ba337c8c890e50eb2013402a8b6300463344621805119a5015601b8c49040e084c6698c4319a101363c38ce1006e31242358cdf08de33748c890e50eb211c467280a700a2334c2f880550aae013202ac0371892001c5a58b49000200940118cdb19a2424c0cb8bff05fe0c4ca0e4051806e3124103805080970e54667403780aa16f401b805f0096335a02fc15b006e01542de81db19ba017c674844d012611ac2158cdf0ff60e9c8944037811e339c05a8cd7042e015402f8ce901aa334c2f885eb011e339c05a8cd7016e338434681db19ba11342de8555199e2d2c5a48037199615e49ef87fb0ffa411c80383e510ae137c88c8cd8806f0354669808f19ce02d466b80b719c2076c66e844d012a01542de8555199e001c0ae816527be1fec3fb904707c213cc1f283a719b6208c66f803713524c420b2c05f19d202dc6708555199e15c42bb900d19c903560ed8cdd011e339c05b8ce1089a02d466b8095012201542de8555199e1eec1458165042101560ed8cdd011e339c2aa8ccf00aa334c2e280d50122025405a80b70f76335c6708211051611340b2c57918c6241a06ac1db19ba023c673805519a6171402f8ce90aaa333c06a816519ae1e1c3058ce10126337c2268471074e33941f08ebd10b5059666981db00be33a40478ce70402024c232817919c103560ed8cdd011e339c02a8cd30b8a017c674804b19ae1a340b2404b83b6337402f8ce90096155466787870c1633840498cdf014e113423883a719ca0f842bb90470ff6035423e40558096155466781ef188e07ac2708bef19aa0044668805503b633740478ce7012a02d405b8cd719c20a2412d820d089a4a420edc04b03b607d41138cd10446334c29081ea8447023c673805f19d242a466b81db016e33843468222844f07d40478ce700be33a48548cd703b602dc670868d09c2334c111c28b0402088c3fe9007044d088e0fa808f19ce017c67490a919ae076c05b8ce10d1a40e4237822307e507d60478ce700be33a48548cd703b602dc670868d2072001c2de85f319a60a2c10081f50f721efc85187df03b2063c0c88cd1006a006c111c3ad076a336c9cb8cde83eb017c67490a919ae023c67385f319a6080414581db016e3384346822683b7017c979417b84b60ab202fc05f02b705ec670405f80be33740478ce702e2335c05a804b03b5017e025808f19ce017c048815b19ae076e1a68f532091056e02f846719be1554667846d19ca05842308ce10aee023c6738687014e1124048804b051e120406acf531831017e0478ce700be1f6c77c405f90f6012c02f8cd3068e03540ad8ce482f7012c9d6415b80961554667936703d233845f784510a1103562aa8ccf08ba058404980b70a12338202fc05f19ca11740478ce70aaa333c423887a8097035466b815b014e338421c80d519ae1f6c66e81f301aa335c1148cd10446334c0478ce702b6029c670878719d2170c7ea87a521ca001c22f846319be33945b2884d09be012a0adc0d519ae08a4668822319a6064405a81f3011e339c3ed844902b60a6414b8ce919b242a4305946f19ba337c1d383e10fce3e0c7d081da82b7023c67380d519ae1f6c224822319a607cc2aa8ccf02b633a4854847119ba33942e28161120d056e0478ce701aa335c3ed84490446334c1148cd103e6155466785c31faa428c828816119ca118c9f6846d19c21d0c67140d582b633840478ce7238a03540adc1f30aaa333c0fa8cd307220974665815d02b611dc66e415b811e339c34690390aaa333c0ad817b0f22401c6fe82b319aa096474e415b8aaa333c2bb815a88ef07d46698555199e0974665815d072240e40478ce702e233a423b857719ca3b743c08b89120111de226817b0f264f7a12ec555199e07d46698391011e339c34681f3000e15e40878bef062a3364146885709fa1efc66e87df089a4f7a0fac08f19ce1a340f98555199e001c14581f5199615e41088cdd044e1efc3ef885b16623392113d0390aaa511a108c28b089a17149ef87fb208e428c4fa41f5851640e40f9808f19ce1554667815d03ea337422690ca83eb1554667815d0516023c673868d207225f40adc05f19c9023e2aa8ccf02b6332c0ae825d19c2029c04781f3045e089c1168cd719a6334468e8391060a422c3d090a31f061e3c3dc875b056211dc51e408f842233a40478cdd20a6004c02d408f8aaa333c0ad8ccb04ba3384053808f19ae3474226815d20a2411c45984f71e16334c0fa8cd08423023c66b858519ba0974670821119a6512c273458584ba3384228808f19ae34740538555199e056c665815d00be33942bb8fa50eb50976a2b8603063233a40ad8ccb0aaa333c9b38ce508ba1d9c668815d2072347412e8585044e334c1828f7921151616301831919d2056c05b805500263a9ca32858484bb347481c8603063233a40ad8ccb0aaa333c9b38ce508ba057466e8eab09d2004401b905d19b650ec1d18cd307ce089c2de8be705fe07b20adc6030b62137c0ad8ce10ece0c646688ce904ba338c27c902b275a1c8c66e8cd7044e336ca2c8cd284bb056c67080b71df6155466785b102b633849b38ce50aea180c18c8ce908ba097426f8cdd1d5600dc66d8a3b0fca1e3c3ad8fe719ad1d6e81c906a84bb1554667816126ce33920adc555199e) (ReplayFast.packedGroup 6 0xdc6248299022a07e4668826f19aa0de40ca805e80b3012c001803718920e1402c8cd3023e333c0808ce102b633a4238810719ca021c3f2415b806e312414c82030229040601b8c49023e333c04f8449000e0c64548845f1ff233a46728cdf02c2414482390a316ca21342ca81011995047e01b8c49072a3364101829727821e94872810719d204546708a911bd5045601b8c49014e41ea083c31908d60a4c670405980a21c7c001804b009a50840018ce70bc233a402882bd04b2012c0268449006e312402c8ce1014e047c6728379020e335466c93a9062a0e546659351199d01662248a9108be339402c8cde820f000c67380371892047c6f540518006012c026844919ce00dc6248a9b059a33a43538ce1014e041c7fe8b611fa6334c0648cd10046303ca2a874f1f62464466f846900a23392083c0371892041c66980c90b7d041e01b870281934e8484940558006012c66e804d19ce00dc6248b4b00aa032416686a3172a083c0e48cd0819300dc624863b04f216fa02fc7af19ca18cc3f940558006012c66e804d19ce00dc6248b4b16920154670805f153611ac66f919121ca1d64a2a8023152a334202fc44919ba00dc624804b00aa33840538ffd16c2000c0268b4b169233a47e98cd300be337c2348ce506f233547dd8720810f1e3c1d4405f8892337402580371892015467080a716c23ff46748fd319a6000c6738b4b16920fec239811f0d461c8202ac003009601342248ce706321a9c548845f19d20b346728cdf04b21a9c02c8cd300aa33445a28cd50c6620e202cc3a700a20f9c3f087e51fa23bcc02c82ff07f2021c8b6405983d24ea47ca405189d2014202ac25916963f540c8879d1fa218b43d5895d04e63352026cce7006e31240f9822b044a33446698023009a33a47ea87a51f7243943a7945519c22a4422f8ce519be21345b28051820e332a026c0371892008c003831908e2338467280a7181e165417f804c8097000c673803718920144669805f03e608ac668802300aa016466e85cf0ba217240258ce906321a745a18ce104b2029c124945519ca1d3c3a88fb10f2e06dc174811508d6337c1d390d10e66139427480c8822b173c67485bd16962d243c5867c80b3000c67385bd00b23384353846107ee1264767862280b3015401b8c490006339c02f822b19a2008c0f9805119a616f4049844908da119c2378ce519be33a414c805919b60eb41fa80a7006e3124a2a8fdf0e9e05ac7d88ccb0a02185c27c84d728463f3a02cc47508423f241d294550cc21d3c3ec840480ab000c673805f045633440f9805119a6016402a8ce10096337404980a7006e3124224846d08de339467482990486336461890a32689012e001805119a6017c02a8ce105860e1401b8c4919ce08ac668802303e60924a2a8ce50e9e1d547dc878f268a0ea40258cd880b300dc624800319ce017c1158cd1004607cc0288cd30126015467080a7022a0b3c12c805919ba173c2e885c9049233a4a2a8ce508d61d3c3a88cdf1f621e5c1d390d1036e1ccc27284e905d2032635f85370191016667080a7089200dc624846d08ce11bc6728ce905320594671815b02be01646654165804615cca2a8fcf0ea210849fa879705d606da0afc0071fb104560538449006e31241158cd1004607cc00386850d3a33a414c85cf19ba11b467280db19c6056c02c80d59fb2332a02fc05119a616f40018ce700be023c67485cf19ba2ed406a8ce10d4e30ac75b8461059604545a640d58006339c02f808f19d2014466985cf19ba16f45da8cdf08ae0a6401b8c4916962d2405380d5012640f416482d108da09bc3428ce519a21c840fc802301b6338c7ef815b82c2333c2c48fc081b715cc559945481ab029c0018ce700be023c674805119a6173c66e85bd176a337c22b829919aa065406a8cdb075a3ad41fa9303262a339481e82590c961eac2b187ad19c63e4c81040d588ae0e944c787f8811f1a74168405f80a2334c0018ce700be1a743538ce919c20a642e78cdd064e00dc624809308da3394121945280bf000c2de862719cd015618c8ce90b9e057a028c5bd0006339c112805116223382028c5bd0006339c1128c4719aa0144674809300be337401b8c49206a0de4672824908d226e466f8633006e31246218cd1044a083c4e84051844a1a7454d94210caa19ea001c0371892000c2de805500a2334c1a78c4319a2017c66e85c119d21e1c047405f806e31240ef85ca80a351bc001404d93e2008c4364003806e312410d804d19d2000c0288cd28007000c0268ce90c0600dc62480070126112402f8cdd1a5e056c67084630f2a33940b2909319a2035408780da82cb00dc62483f92096021c06d415b806e31240038b4b1692029c06a8cd12126065c37d8bff19b613cc01280d9a1ca1d64a2a405f8892001c21c846d07d60fbc6708ce500be007400d81e70825017e01b8c490872338434380a728aa1d5c3ac87cd0fbe186424187010ae215cc7c24003806e312402f8cd3069e310c668800301aa337421c81df19c1000e01b8c490006036a06ac0371892008c5b18cdf08be023e1d58ce080bf0134674805181260a6401b8c490892014439e8cdd0872338434387d5032a3354613819119a1014601b8c49000e036c06c87e71f06415c087404d806e31243c38ce10126))) (q (ReplayFast.packedGroup 6 0x333c0268cd92126334442f80371892424c66880230006001466580bd19c205a404a81f327523354a2e9095261902ae02680371892035410581ff015633440cb8cd281ab000c04a8037189200146658cd902d203542ff8cd281ab01340028ccb19b205a401b8c4900060254411874f010e336c06a801d004633440cb80371892001c0f881e90b7a006c98883ad19be088466e914719cd03560028ccb19b205a401b8c49000602547ef4087806e31240128086815700dc62481f303fe07a466940878006025401b80491891013666c804d010e334a053c103049e3eba043c2ff000a332c0b48003012a208c82887892026021c0028ccb02d2000c01b8c49000e338460880bd199e335c3cd838f0eed021e0028ccb02d200dc62482ff010e409c66b408f832e2ffa043c003006e31240028ccb05fe0adc0f2911480ab208c7f7874f22d5013600281d306390016001800500aa07cc160804c80ab015466980371892080c0438385009b0154669804d1f72144c17f903719aa00146138cd10156029a043c05519a601347dc851305fe40dc66a85b10dfa000c00280b9199e02f4670803718922d2c5a488b1057609340d2818f09e2075c67180890619015601b8c490006001405c8ccf0a260c5466c81fb19aa0e3415b81e503ce093461382bb19a2083c458404d8b62000c01b8c49000a013466982b70df21d3c04a800716962d24337910719a2336c849819706262ffa026c74f008f00dc62482030017000c04a8037032500162d8800b19ba141467284f919c600dc6248cd7000a334c00180950c8a1e343fd804719c2113c2b9847d090617349ef8c190d16447467340478b62002c66e850519ca13e46718cd7000602ec66781610aea1d6a005ccd7000a334c1458037189207fc2d884df008e1d3c7d88fb9009a021c0ec800b07c501362d884df008e1d3c7d88cd7000a334c1458037189207fc7dc800719c211341ef800b0c82075a023c0371892335c0028cd303fe25fc001400599ae16c40018095006e3124003810f0dfa0c4c10a80050e9e509a002c04d19ba00dc6248cd7000e043c10a831519b20a34001809500aa339c002804719c643a4672845907f2208a002c007021e16c437e84df0b7a0794002872721d90156003810f062616c437e84df16962d2402a85bd0bb6001436d84ff19c90156003810f062a336461b8cd1006e1d94624404d800e043c18985b10dfa000c0488b4b1692140459780d6800b11647d883e48007001c0268cdd011e024c2368ce502d6332c088808f009a3374049846d19ca05ac66583ef00aa33847e6804d19ba00146698003207200dc62484f90a0a338c6728573176a191466f87fb08fa173460c408f812600dc624800320720014669828b009a33742338cdf03fe11b46728c330f6a0154670846f19d21a2c1588385011e029e1bf8cd8811f000c0028cd3051640e40268cdd08ce337c2368ce518661ed402a8ce108de33a43458fe080b305746674055809a3bec66e404d800e01340458054809b0014669804d19c2021c01b8c49000607fc14590390e79015602a873b00b1021e2e7808680b3023c229805919bd023e0268ce100060014669828b006e31240ff9039020a071c043c5c5063233a202cc04d202e338202ac003000a334c01b8144809b0f6c001800519a600dc62481ff02f2024a025c1a319c90016001803718920014670901719be013466e82150095013600285e880970014670804b02423392025c453000a33840019039006e31240258ce7063233a414784ef20963f7c2de8023186e3342025c3a7000640e401b8c49012611946748bf521ca1d649dd4005800640e414e80371892001467382190d1a024c224804b086633740b88ce9069611c423581f119ca337c17f83f9009a332c18a91c919b10136274810b21a2000406c404b806e312467380030d1a086423a9039053a001c0258cdd0be611b423383ef19d21abc6728cdf13a607940f1811700aa0942025c5bd089200dc62480030d1a086481c817119d211c4235867719ca337c8c887e7208e401c3fd93df10b615c4667818d070a4f441598cd504b2413a002c003053a00dc624804b19ba01342de85e119d22884147868b00b2085481c80371892515400e8005004620ec66887e7032e401c0e5825905590166345844d20721d3c3ac8fb10fbe109a026c04b19ba30dc0268cd080a30a240bd404d80060a7401b8c491d52024a025c003207200dc62480070bce3f0c0d18cd119ca008c105844f071233a40d0828f0d1607c406d82ff07f2338c81380d4800700dc6248cd70006339c026805119c2012c66985e703bd01560b58cca809700dc624820300aa334402c8cd519ae012c51b8fb90e9e01446708037156a312202cc05900a2338466b804d0006339c01b8c49012626ec83384670d0a336c66f805f804a3f2202ac05119c2335c026804b00a901660288ce119ae0134025800319ce07cc115822519a2334c02ac0550e9e3ee47ea92f280ab00dc62480a7223d014666b8439009b024c66e804b0006339c01b8c4916962d24224804d00aa1c7c0288059011e2c741688ce919c21a1402f8cd3206a50842f2808719be11a4672837919aa49449f19452810f029c8c890470ff6120c9cb847f0ae2336c20d83cf099a1524671818b1a4a333a02fc2590892) (q (ReplayFast.packedGroup 6 0x3ac0729060836f010450f41a3938e27220d0c61f1fd5067e451892d01c2239a0cac0ad00fd00f601e8a1e832748dc83c8f568323028407d83912235063ea2a844d238d062e5af90d082f70f1492e417981a245f20bac65512b905c616e8dd3251904f61b0813c82db00e48dd4169815a059601c807a82bf2cbc1fa415b803209320a7c015001e072a0a2c6130cca41c4699413f88f21a3a090c3bd082d047e2a39204822f195c74941158cb207048f6410b8e2a2eda084c659057a1ac2083c3cd205104169cf8b248207196c143410185ba2c9479b8399063e00fc62240db8a82165a06cc017002603ca06bca3f146611e451140d5a7e224b2067c33911d5031e77b856c817f05b49b740ab844a0e62053c76f0731023e144825f17d50236302859b1e0d022e05e8ec681130db413540878cbe301202cc51b1fe1015636686cb01de4f1417d83c1266901462a48e54809f0ad41cf404d86ca1d1a025c1c501e20bea024c01b1d0e0f2c9e240478cb63ae201bcf0105fa033c01c814f00f6151c07a400d86ee506a005c4f109f63d0a004cc1d000f41cc57640058cf61a04235864c8007194c5ac400180960bfc0238cd3001a001466580371892002c0008003012a001c004909319a2008c3db804919aa1d3c9d48fd702560b04600813e8013012c17f804719a6003401b8c49001600040468003012a335c05f828f051200246748cd519ba0c6474287b10c0616f42f88cdf16aa3f8c744404b800a332c01b8c49001600040018095000e012c66b80bf051e33a418c93bb025627fc3a7404b808e334c00080051996000c01b8c49000e2d2c5a482b7009633640268cd50f6e0a546688ce92126065c10e85f1061e0152026c04719a600340028ccb006e31240018095000e067c0958ccd10ea008c668826f0499012e00180bd19c2011c669800d000a332c01b8c4900020234044809505364b4c67480490e9e031c6304047800e18d40028ccb0006003401b8c49012a4d7a006c0371892141c00080371892003466c828d0536335c2ab8ce8801b000404680371892003402685be801700040468003006e312405c8cd705160a346698cd900160034105804d19a1002e00080030172335c1468cd9051233541478ce90516334c0468089000a332c0048cdd00161d3c8a784df09c613a4671863f19c90026000828d19b20a2466a828f19d20a2c669808d0112000c04a8091006e31240038b4b169217cc747830f062e495c26f9427229e1d3a000c0051996000c04a80371892011c0458009000201646084009814e335c01b8c4903fe013c6694001808e00dc0538003017e002466f8ccf00a233740028ccb0096334c000874f1fae3ee43b48bb509be16f4a1f884280130014665803708ae11540044001999e012c6698005199600dc62480a7000602fc66b804700a2337404a8049010e000466d8eb720be16f426f8d291de6210a025c0371892029c66b804b008e014466e8003012a02ac66881971f8630246738ce9227a023a055c0371892029c66b804b000602547d78757200e02ac66a909128d63362055c757200e029c66b804b008e014466e8003012a3a1474785e719d2339c34489b110ae0e141c08cd8809f029c66b8047006e31240278374814f011c04580051996000c04a8037189202f4670805980b2140a025c04700a2337404580051996000c04a8091006e312417f804b19a6029c228844b19d2337c1da90f90f764e9a053c0051996000c01b8c4919c2304405e8ccf107a335a025c2ff00a2337404580051996000c04a80371892012c668805919c202f466b820b1f5e029c804874f1802401c7eb810909be1dec67380ab1abe33a2055c00300b2338405e8cd71822333c0288cdd0d12117442b8ce5047e336202cc05119ba00dc624844f08a2339467485f30345012e0288cdd000600dc624804f00b208740f280ab199e3044227804a815700dc624877902e9023e001809508a226c4608944480b3013c4594051800a332c01b844d08b61164670800999d20024672404f832e00dc62481f303d6013c66b821919ce3f0c2f08ed519b9013e00180bd064e3384674844d0be63372026c19703e607ac37d80371892001c5a58b49061e2ffc10a8cdb009e335a023c0371892001c5a58b49009a011c669805103e600341878317042a083c66b8cd1032e0156047804f19b500360f980051996000c04a8037189207a40f78f5d19a2082c1098cd719ce02f405c85e719c2333c66e800d135501460028ccb00aa016402a800b0eae401c3a78fb10f4e0014665816b19ca01340238cd30156335c0018c1101aa0c3c18b80d719ba0364668805119aa067c126808381063082028c003012a2fdc028862f0d0a1a2c5fd8ce881b3000c6088005199600dc624800716962d240cb808f19b613cc1d193690b7a0f7c67181eb09be288431f8ce881af000c6088005199605ac6728163199a00dc6248b4b1692068c5ae863081ab000c02a80051996058c666804d000e048c0be837a808f00146658003012a0354023874f01ae333c0ae882281af3f5c0028ccb0006001c0be89af28bd03561bf804c80ab015400140ab800a332c00180b9199e057402ac095006e3f74624404d800a332c0018095006e312466c8169009a334c1858054809b001466580371892000c0558cd70172) (ReplayFast.packedGroup 6 0x78c62d841d084631620abc12b02ad13762a484d709ba12b4255812b0f0d234e0d988ca8f0f1e1c1e948a5942e06cc52748878b3235d243dc235148608ca43ac2351d4608ca436cb5124352196a03823890bf420c44d485b83ae0bea42cc6150c0e273a42bc36b23a12156057807e865323c419488dc865f0cbc459484d84561ab2214cac90fb215144268d0b01be145c5ab859700c211d4214484d8fb2452a423c36321e51ff65768ac90fb21ff457048439d4a26041b68a0090832aac1b18a52907f0d8c92d483d8a563cd241dc35b06c2260241bcbdb189a466c307480b8c220f1440587fa90571ae476148238cb625721f0c3c507c2202e35986b51d7616ca3fec4791cc11fee8f290f68a7f01dc307815707f614fa3fbc54b270d1fce1af835d13d51fc61ae918c8557194c155473b8e763a52155c2ab0ffe20dc2da823b0b321922142c65b00ee0a1231cc7490c721a423f6d38921591fae5468611151d1cee39d882e8fd30ffc5d847e5a4822b2a3f0c1bf056a0bf411c902f073d1f7e0a5839e8fb70d7c1ad8a008fb34a7c56947d58bde1b6a3e9c6571d951f461e582728f9f03ac97643319202248419888f08f9b3cac08847cb8b4219543278e9d2325078e0f18c568f83181478447bf97c605621e4c3a307911ef61ca831c8f77194c2a18b948f6f0f0477747958f2a0bea3dac0ef16ee1b649e247b181de2ddc36c84d68f5f0e0c1cd47ad841e080c6e5437b86c20dea3d5c65717291e9e376926c8f4b052c3c147a1848221023cec54d0e411e5e36c90808f2b1b6426d479381de1d8a081c077020516b62d68d0a8f2303bc98393c48f1f07f4642478d8cb22e523c5c5410b1d1986330868e8f13166c30285b28f0f010491e460993aa1824573478180862cfa3bfcd9b060a35a23bdc30b1cbd1de66f48203194917f636b86cd0da61b647cf85fc8eef0884a024767834a19323b2c36d1ddd11f61b5847c8ec7152426e475b812201f23acc10f1e99020e041827e8ea348044df4135826a33e2346c55f13351a1e343868d1c851d3e9049185164504d609a8137025e33ca322c5530c891d0e2288f6a8e7b02cc1cf473b8f6609a2288d2a515da184c4ea45038e7e00a223ed35701c2146210fc21f1f6d05ae0b584e917e6140a20fc6fd0a22400436886d90e6501a6225841f08fa1d8c03447359d0e136a214c3c508511cce46d93268e4f0eec6e940fb841e03ea391c25d14e11c0e1b0835d12f1124624886ac8d7f32e4662469f82d64dba34cc1bf05f91a2658a8b188cfb146c498466f89e62dac59e46458abe2992321c03327b9190618a81f08c7f0cb4470463b947e4dc451c4637914e038447546359a72000230cce750d1238ea0a8cf6f02a1185e0958150893302f424c460b9b7224822ffc54309161ac422180af0b5117e636c84ab095a49fc5bb45f3878a46e476145f1802e2f2a2f5c6cd0dae17e22d4c44322c210f2124c4a5023a0922125c24b0b524c7a2f4c83f254d179623c86928ba3066c0e645cd8e0247da2e5c755202107ee2a981fa8b931b5c36a810d01b9171611d8dce83f704740fd45c38372070400d45bf86e20ddc4bd45b189522eea2cac93311520384476458580ea0f349624579a316294a2bace8b185d15ce48788c1066a23aa2b1c48b0d61155e2ed83228aab089429ecc2104fd0f961f289408a43250c4878173114d146640582f28a131b3436285088a270d7488045098da61b649a5450786ba0d844b845058dbe2a0a15bc605056d140e22c8a7c89ff1bb48ef44fd813623ea27dc65126f1057e361815e859702f416544f78e2a05d2279c44d147513be2a3928a86a33ecc1a844e78cae2cb2272c7152755138e15e939a89c3007c6f944838df24e4a240c46b26c911fe0fb934488ef19649874169829205a222fc6512785116e25493ca88af0b9497a44558ca24bba229c6f3222110e600788d288671b847af429b85362482215c2e323f5109e1d683b709b510860568734882700fc7994085860a080c43a808513c910163218f1087f31b2c84b415f8d921b5c367815e87cf03b4073906087cb229448643e1878a147c9ec43db8b36146430291711d850eae32c8b32875315649018bc326610e9e16092e4874b0ddc8b1438f83ce06a21c5d02b073d0e062a28bd686f7047492343798a8a3c821bac4a11d0214f406f927086ab0e2c42a434f81b20f4a1a5c54527f10d1e1e78d52864f1bcc79643198a86475a189cd31092e163a186c1b317a50c2e1858b210cd22c8a185c6630cca2c7a165c4650d3d0b261b680631d2e09b20a2c2a102890ade2cd914926e64012159c6810c8d0236332808c8537245428d89168527439c48c42738a8e13520efc4d103bd09ae2c6832483b7076c6758cec84cf144406592b881f3010426883d101f1097616b835d05e5096e816832284a34ab4780424f8a521c4a124c3ff102e18da121c55f267504e609c857c847f1a4442c857c844f0b6442e42238ae6452210cc1b3104e1f048fe85b484270dbc348884f1d161cba108c0ed09a23a0a106c47113d2042c341420b889a26aa100c6990e4107fe06c85ab1e3a004407941fb9e7e07d644487d310264a141aa41ef88d2456a0f1ccb3083e32c20efc04122f20f520edc06119d635ac1338d7a83b323c4197890083af004400a80f4838f)))) (q (q (ReplayFast.packedGroup 6 0x3baa4dcc6e10096496221cc4390c3a2c844dc8f3717ef0b0c5c4902f1a4126e64dc8b2097e707944da45f98bf213bc5ae4a218c3a3bdc0c380b30176288411b42658dc206dc1328a1e93bb16944ee443996420b7437d81e506462cac592843917e6440a5fac3ed0c012fce16e86fb03ca0c8c5008bf18a2e2fbe59281bb020a3cdc0bc81050df607944d5906107da3ca49e3918e97d749e49514be185ba1bec0f283230dc2043493c927e97b73c0c0f7851497af2d741e5879097970b7c221810725d52536714894d1c292f0e331885111124e0c3484bb78db212b45d8c4ab25451a1e15a82388c331a1c30c4b8b8bfa0be25bbc14904fd2dc69e3920696df129442e407d8a8a06047c08b5d056a0b0400b801300fa4eba5b5cb1116cf09dc5f0467d8cfa24ea47aca8b0a3e23d208ac07102292a0632c8a8109c517f636285fc940f0d6c5034b659a4633d46298d92960f154c583420d841a1aba4b2c35f06c22592541c03b15052d8e77b868296c30b0c5afc239207608da5aecb5b038606ec5ab4b5b9e020bf407592ea96af4bac3e782f896ab0f147974b519e020be45a6c14f2865216e16f885a8d571aac79386b096972a041404b4994360db44c44b478e020cc25a2ceaf01b216c25a1c65b166d2cf694a859296774edc47e490d8dbe2432505d2eb13bb110c17c496386b60d7c505485790ae258c1b4896a8a330dac28c495b93ba07d44ad4b31850e2cb67a3823896571854590c70100a92c761df92e2962b4b2407a4b11807600fc0ac4b098dae096a570c4b111452b6e15a8f80956b459c4984ab386a200a2555c8f30b252a562a0847122712a4e68a8cc11b124d846d24a91867622424cad19713292a0e03c82a51a11228e37e932a82e7228c0b9893e950346f41414a7d8f06180c084d34f217a04224f8c48f090e024a28dc92d0a3624da2ffc9f10cae467c2ff4a0786be281a522c36b2215290e28e893694830b74a1a8a3d9e3a4b6a51dc38d0af928e600c80130395192e007807c8c2b1854303891a834f069c32549a586ba269251bc2dd164a4e8418f4a2da74228524d2c35f134926fe048856a8c2b26fc30a88b294471b7c74392f894431abc847931d0e3a1ac250cc013150128561918a0185ba044406582f8888703c44d6403d887a00f422149ff867622ca4fac6d50bda14524f8c657239927963e78f368b63116c2d849e1a792135a355c71f0d5516c61e985b0938f1b542809318937f4fcc4df90771373079437d89b8937f180c16193bf1a4226ee85f8b8893730b744dac37f063d26c69d2815286f712942af837a935f50d40eb810d083d26b6074801a93570b7479b9137130126a622b92648a33127c07085190975269e0f081bb0469260693f8b24915f22bc70e4847908e26041b58a44907f20fc912499b9dfa246a477c4af251d204e0c187eb85820e7a066c0cd01e91f9674387d08dd31f9455f43778cc604fa0fac36106ee3cc42a9811d03e9015649080550dd20cc239bc67117391ba6487863f870647722d6c3610b59158e32b85628a7f148c2d841fb86c207ea1d2c6571ffd089e120910880ab24849da88f1044e015437443538482499a113d3f311e2089c077854900aa0e9429f405580aa0d4a31cc2b5273a460202ac05506ba237226ec4dd00ee23ba02ac2270a9223c4077835f00aa0e9628b87b10ec6137426b88ef008617e403b8b3e80ab03bc02a8a1b0d32243a02ac3770c220e947a48f510ac2443443488670cbe209c745805501de3cc42af8639142a2b6c56e93e90b421a649d48f8a8c7315245b78ad714261c545c54227924218e411387368af318fc5444227844e1fac409832d0af1204e11386390fd6440c196881306b11fae11386390fd6440c4cd83588c73089c84387f30fe20d745248a410af20ddc31c88138a2e0e048fb463989421b943fd85610e96291c2a980df00ee4c6c52644298cc618e2113c429044e1cde37488f08b5b04742d646e986ee3ce484493b9023a226a2d6c9a7136910a6113835386c2226a113c331044e14443f5837713524fcc5698aed0b5a12841af8a1d10261a647708888844f0cc411386e915a62a3c37782d906ee128479c907f0e6e3a2c84485530b321674395835315c22bac32f823b0302192432984288dd3089c19889a9220514fe3748f3c844f0cc44d4822715da2a3c1bb835f143a204c29f88889353145c1c094369337145c97d838183020e041a5422793361ba4384886910ce3a2c48789ab044d266e7a4899b10d1204e3778bb91e622bac4d48ae08a7f2b4c250875310262e9474083c10fb2037c29f49ab86ee266a29fc54b0a7d089e1af822714223cc415a8f811595089e3a991e509423a0411380df0b3a1a6417c8a19141e1b4c3298ffe9337204c3a98a8913362e941af84a11d02152c1e089fb01be14fa4d4c6550a8a1c545ca45ad95a62a3c16c86ef094216b24cdca89151a202e4058a869323150c764498f8cee024a4c3c6771f7e119c5ac497f899e0be24bec17300c645424bdc33511b925c61948900902f0474252881692af010c7434817902e37da4a0c1b304b9248e1608092921f23c419988b2921b12a4947490781ba23ee083801a8f2b136c3ca84ad095607140de801a84932b645648249131523ce048818491df152426b84ad02ad1e1e2f7864e83c7) (q (ReplayFast.packedGroup 6 0x32c402a458b8b1602ec77b884b092931c61ec865918da180c10d86e10c363cb436386cd172a0be406f888116ea3eb4425817b923a245c48a817b122522062c5888098db231c1ec852f0c42186c1cc8c5199720e0a5f3c91524aa244a463c60304360f6416182bd072a1a8c0648ced063a1144274829b0d7f27ec47f8897118e0db488144e99a523cb2228c52f0a5616245a883338da6257210dc21b07360a5679b838284370f645c482f50f062d4204fc8b312420ccc47840998132080c7088e071c2e36c46bb84e9013d081610d820518f6324c6488c9f18a231b46468c97074611442e0829502ba320a04ccc9d194a31fc62f8c710d7e0a4404c830517cd32866cf8d9d1b4636642258da0939300fc4b049c39396272489089d492b7256c4e143039bca0c0c6bc86331ae132666508bd597aa07f41018ca897ab326410a8df093f727ec18283011b0127ee5ea8df88e771cec4fd4d2f8e1a34a63668b5087b30f6448e4cf5a50e0f521ecc6e107b21c04595852f053633d46948ced1a5e3c0417e86d31a631b3436b8033162934be0f9838505ce087c11681bb037e095433f4d298d1633d2692c017002603d2691ca7f05f9347649a8e7899eb0f645908cf507b21c0414d852f1656347433d91411cf934762de8701053614bc5958ced1b161d7437082ff1e6e0b745f88a151962034431893211cd60dbc0b5856099eb33d41ec45878b0e33e68aa865c99eb1c04311823d0c5919fe6c58e15060a25322f5c5eb21360fac33f4cf384822872677d0bf1ae50f661ec892099db10e416e8c5a99d7168c2fd9157077d2b4e66184e11a2d2b265768ad315ce17cc5644ce983960b3400c819d01222fec9164a1585ba1bec50a4ce781720b3265ec5e3165e006a658c6e119613076297829b0eb90f6660e868b07b237ec7f5870d0d9a3c048508cbd19cb307c4594cbd8e261c3436386cd1e0244fc17c803f01ea32f42c48b9504f2053a65ecfeb0f5d1de64598779197a081464a47798436080c3bc8e1b0c6638325b4c2031c352626459840f842a083c1018dc681c72da407143d98c06247c1ec891481830e5415286e11eba176c18a82ff1e6e2fc49d080c1259209bc15d809308021d84336853521be103c224829501323fba0facadf03ea26223d3c9d30f4e272a183c9c113a60c1c9364ce38a56060c2c4807906a21c82010c021003e0002650d2fd139530768558c1d0fc2321264acca1192933860f88236983b42ac60e8c85990a247a66fc35107313376020804305f9336e1c18398997b32f46528633199117a6576865d087e1bb433185e91785336632e91f9087d335e85c805701e20bf266ac9b30fd601e2669c4d1186f0f2c61b4cd18a8e2edc13984d7079603a43e9c7d325451a2e85a8fb705f9186630c8e7d1c821a2c73949ad8de642ac5fd81870736332c4d68382999f024477b8ed0999b424c0f48f011efa0bf24d6c6e1164a3cdc08282dd143206f44d64a8d8aa62a32665c383145b2c9416e8a2c99732c9416e86f71eb22852659c6d7077d277636b85a313b932c679b8bf10df64b221ecc9170dda0f62642c91b1d22232a631c24114510f6624f83d917852c2e24c915d073d2a362af8b0a83eb07d45464693951a3b8c50d457b8af61a4a630d3c727c5316e78082f9007e3b322f6c5ed06452f0656b8acf17822b7262cc1d10c59315e77b915c98a73fac37b82dd020a2c940e5822114292fb65f683be9803300417e4c1d856a1a640df8c1d14fd17ce302859b0be50c6627384191dce23cc18c4c4da39e3fd42734c49894247aa5b6c48b16da473a5fecbfd20c24be2246c9b300f212342cb417b893e05ea622c6b9097920ae28f857e85e320ac178485d895209ca15fc1ab24d901ae15f806b01250f662ce882710ba3a5416983d8986f1f4c17c47638782037c3b14c2b8a664ae260ccc4d008e06f49884931989a4c4402346378c6e24c2501c35f14052f2e0df82b98cb20ae442c49f58dc24ada42cc281050e3a149ce47d38db22f2a304c6c913e90f8628f83e084332164304420b86d20862064c2bd0191027e04f820a8f771c543dd47b189161f4a07dc5490f61008e01180fa981f1c6c86744ef895613ba3fcc14b099e03da108c4c50421112e22587f8811f026c0474bf78dc205c25f8c2dd28692fbe10d925e832308540c8418b804a062a18dc28b0635032611580c8936f0894a08451b8a36252a4d5cf770349265614c907a932707dc4db45f9932a147c28e8992847b30c45908f37047a18745fb423d96420b7437d81e506463cdc065811117e22c84618823d1e6e03945928c2b0bf22cac38081e50df626ac5f784830a6608ac7c045f9847a303c618938d01de17e417c86d30c7e1974599407d81de17e403e4c01808229fa5f7cbe117de187461f4439a7324cdc089423d8872303c1af83611125074615a823d183207446108c00986b0d7c4654c3381de403a618cc0f0fb610e2502c35b06be2812615c6fb05ba079479b832301ca0442504c35b06be2822497c7fb125d30a632d806f27c9307601c80330aaa08c20e8c2b50d3206fc5b980f1183215540e8807a97eb1be436b8bf525d50a1612b8284847b06fc11e8c2118334cf40df82311e8e14247754c118dae1b3436c83bf22ae180221cc439181f2e145904c099e8e0a1a600c1bf165a) (ReplayFast.packedGroup 6 0xebc18382bd054a1012183c065037a071450583af060e1c6438f885a84e709cc20a8ef7073d10160de81c51d0e1da40e884051e6e0be481481e91822105a202c2bb04f206f44ee876903a21b842219157080a177476285f70bf61bec84945dd8a62133c4ae924f084324d43af44058a8e488a033c1c5037a01943708067080a19643c190f11d0e0424210905903061b4c12b8b4b05f2227427344218cb23bdc0c3919901760a0c40186ad0a121772202c067038a06f403281d10e72101438c865b073e4ec41e98e8717ee0eb47ae8421129a0c9c31685fb217a4f1c3c5494d8a5213443168b8a8843019c39c840500ca074438c81c50cb64ec40de8e8717ee3d741cc836f03561084193862d0a221e9e60f87a713a110860338739080a196c03281d10e3207149d881bd1d0e2fdc7ae83d3075a277429889ad232510160de80650dc210145de839f07321b4c40182f9113a10822fed2f70bf922761e584428e7307140de80650e721c6438f885b113a3a1c5dd489d80ca1c7c98487190a5203a42628bf700a9216e0e281bd0dc227743ca8e8705ea135436d86f30a611ce603381bd00ca1b8439c8541177a0e7c1cc86d110063f2c12b8bbb1696163421e473980ce10160de8307873e3bdc8cc82570505019e0de806503a20af40338dfb0a220d14183805486674c1c26c430780ca1b8479b82dd1432110a0f6c5470889019e13c82bd00ca074431686f31e5a019c26884cd06660be2033c2a500ca0af413c81d10c5a1bcc796852903da180c2de81bd035610140f48cbb12ba133c0338395087215a449a8d8311e1019e17c9419087215a41cd836f126a030c033873904060c1c4ad4739887e078c63b8c7d18d204bc44e406796ca326c70080671a05030e7078d63197e030c6c344058de63cb479b8a15098a40d439c83bf088507b6249854719a61112032c6e103da1c5403284051e0234c417e440599de019603281ed0e2a1b844a6885b0ca22e248ee845106de070c0df888119c61ac49de860305361014339c915122624848f28eb2880b1b84032885b171225340f6865108a206fc8ee81c319c606ec63d871511021ac4356867323324ef414d82210d0a33b41c287bb087e031c49a84051b12384c18292fe90b725340328c6d18fe2c9442d82391dae188a63fcc6d00ca06ac0df891b123e226c9aa88ca98f70f3c1ea83af0ca6169c9774c718caa4602636c065215607b42d0871518f5253603282c3129a2c94616cb4d215601525eac7692426193a4a6cbd5129a0152001c4930596405c0014bd580ca25341618a93a1562d32543ca871526360a5a6c91f1236199409b4a938abe2b024a6c065045608740dd82b5058607cc1c282e705fe3fac50a852f05360024126894c8f0f1c7c5ac46bf892e119480b87868cff30b432744e989260b2c4aa415d926a3624709830515250196345815d0d7e13a40ae81ed00ca194433f8c6d0d6119fe274815d00ca042467681ed072a309c6978dcf18860c7402a44e9873e019415e815d03da0e6c1b784e90cbe19c4697829b245513a603282bd03da194433f415d89d20574228cb2519b505760ae84e910b607b40328651057a1144128824d18e10576274885b00ca07b43288783073e3c0434e824d02b913a65a68f3719b62f5403281ed0ca20af4613845109d231c25a6cbd500ca07b432887150dc2037c0eb8b4d07320dbc44086ad0ce207ac51a81830a5603325a6c2bd16992f560328bd503d931c66e7862897ab19443c1839f0d3a19fe5a682f9184e057636b864880cb0194592805500ca216c59281ed04a2470c780852b0dae189c0ae8589030613dc4c7821b0ed20f66126864e843707a48c9415d80ca231a09bc8f127d6226a002c0050c9103361498c9880cb086c1ec829b19da019429781ab03da1c542888cc3019a08541018e411c2a0e548498c43264232c2066c8c3112223041b0939080cb2f54676821b07b20a6c2888cc31b860e7c6c5815d070a0b9c1528c271a2e007c032814f17e2424c33f82031c29019612c81c500ca04c409b8da7019a359a17bc9b305ee00125eac21b07b214ba4d9c5ef0c910f660f687130e1a3fac36682f9007e1ebc29580f50b1213dc0a7421b8dc23b140f6852b0f76145c30181ab17cd07b61ec821b03da26cc5c489bba05e0bf24d9c68b03db086c42d8b2507b207b416182390c3a4fda4c4d1c300a907b610d81ed0d7f470c2ebcb2500a907b610d81ed04a20a6c2eb885b04aa26ec5928ced05fa26cc35f8cff03d22f5445546bf84a22c943018395199a1afa0f6c5d70436216c12a89bb164a0f64297861b08a20bf40f690db0d46232c4c48c4e808301041ea49bb8436231e59287ae8baf086c1ec858b89c61424780421b87b2086c4dd8fb68437162c10d85d70e260a6c3ae83d90dc2231c8ee82c3038608dc02a8f3717e2348418b8f1d162931b605d81870912024a463c58b0436175c3898c7e8baf0f64297870d1bf63fac3668b6116a1086e2c5821b02120f622c5cc6d07b2162c2eb829b0eba231c301821b0dc231c46418c8d0cae32466488c939e6e0152648c0df02f532361ec83990536476432f836f1ea22482641c3d918da162c2eb8c7f96a20b7402a4c718d4222022ebd3bd09d1162e636821b07b21b840df865918e20a6c314875d172a162c5ba85d718f7))) (q (ReplayFast.packedGroup 6 0x419450a86290432105c672834504021de2015c037013a019404c802b008601a42a082050376204c6688a0b00f619741d78b95080200a407e8351072a14d2102c04300d21b847ae8b3f0396132c762824f0a220d140cd8b210dfe27542c58c1e813b01940158f3701d200dc04c804300d23cd42a081e9013a06ec0718009068a2e5495f865c81c7079450a409d80ca00dc04c802b008601a479a81e91e6e09cc07485410dc24a249d0851120ca28541a2867b172a048c21b85970306308c42d8e1b1c56363c6648dab14560a4407140698a82134417c86d319a60812015c0650132150401b930904e600ac5dd8bb717761b2c79685410da22e5404e825f19f201a212fc62d19a2197204ecbbb0d961b54368854126120bd407886e11352065c74340698a220d145ca8b2115d617a456c402b80ca00ac04c852900a900ae2e7806501321504984803704e6161c2948541261203a42b885e304be1da421f865d172a3c441a287250e9a100433687450e9e00ac04e824100d1097e0f9857104be2854004867b10b639dc7368e671a363324211844d00563f3a12fc1f3070a087482781e5073e002433d885b0b06044473b8d1b1c56392473f8d8f0512097c34f45e38ae228e428893a1068a28545ca83f50cf6197420d885b1cee39b47338d1b1c363324226802b04063f3a2c3c03701321b842c6839f017a405c166821d1976161a2e7c065013200dc2a0930904e615042949309098a0bd407480f10dc218b431181bb0456204c50589dd073217f41a88721077e1974203809288c3157c49e4273854a3cea0f4c62d0c46088450a411f89a207a204cc099023e2c940f4806505fa3c043698b250a62133c8e1895d0d46336a08fc06501323c0416f82fd01e200dc50586d3023e134c1e582058cba2e5208fc099164a07a401b8531023e0746855823c823f0264780806505fa00dc37086d3099e1c8432e80991e021b6436b806505be0bf4078803714161b8436984cf0e42047c0e88769087e336479d41d18132019429891c30c4e3c0416f8b250dae1b4c4d6821a823f124c585842d08c20efa04cc06503a20264298860b0eba141408f8b8905863bdc1928bb7040a1abc358871f09ae1a0c17a8a20840b047c11081d100ca06ec0e18a0b002e044404c85310c161d742828037010209ca08fc1d100ca0264298860b0eba141401b9289023e019404c8531006e0ccc39c80f10a72285402a411f83a2019404c85310c161d7428280371472433404c8629006e28e4370806503a214c4305875d0a0a047c199841701e214e40e58a1519b6067437082c70d461a745ca84c90336178c9968092823f1a84102409983a23c9404c862123a62d8204cc1d11e4a1a1401b806501321c4c7968f350d961b1c36690a11472047c17c83f501e20f4c04090651766135477284170bd624d42e745eb8dc208163538881073d02660e88f25006e019437085eb0e1a3fac36386cd0872428408f82f901e2134426780810e4228e483286a501320e7c5b186ae81333c941fa870d0d8e047c16382010126112477b8779246a22cc10280988ef31de448e46a58d4a0e7c77b83248bd70744792803714720fd40e88037029e17ac03280670e161b842b489350ebe2acc51c875f023e105c79286850396314c078803b21424c2478885cf9166173c34e8fad10920e7a2e7cab91936078c65b8cc70b9e2b1255cc203014738147008e0f1c1638646f383a30146112a559c0110336131459f45eb9e4a0194353839f07323bdc08883251eb2252408f450987ee10b41df41d1806e074411ecc851239074601b806503a20c9c30585090bd608f46908054847b01940e883270c16142411e81c30442285466893b1006e020421c827383e604942b4815c847b019401b81d1064e182c28485eb047a06ec0e1875d03561b8419982f5156608dc5db89dd141609cc31883be9567180c4c58a1d15d60db485645eb8376070c3ae86e1058208741158bb719a2282c32e85eb05f22ae4675897f87d6024a2fec769156632f22c5c62d0a7233a2284c1d1064e144431685dc83a300dc29890ab0de60744665839883a300dc29890ab03a2339c1cd41d18a6242ac01b86f31995019e02184d1167d00de03281d100ce2c942c580370c4e26220f4c25100a900de032806705fa03c478082df0b162c940e880370a8217f42948c590dae1b340f485eb242900de032806705fa3c0401b865b12fe0e7c0b4850904fd17f636c8b2504a2135431685fc92ff0aec4bf8187073525fe03388bf964a0e0a3d3c8bf117622d45c788c0806f3c0416f86cd0da61b6437090c9006e4d2c14040379e020b7c17e80f114161b4c2c58b2503a20aec0f49415006e17ac411862c80cf01940e8806712fe1e9c32c878320b2042436390af0c511e9e032897f00ce06ac0e886e10c4e093c10c8345177a09e41cc836f1eb21e9a4bfc067035601940e8897f0c4e1ce429884051fd609e485089cf983e273c3e089d292ff0af432c8783030e02ec974495b8c1619ec4a6ce7d10b7450488b44058a623d6c20247398e2617ee10c85dd8c1624d42b48e78880b14c4386895d060f1b344bf406780ca019c3b48307080a0af432c8783225a060c0494405838a06f45058017075e3a1c5dd852903a23164288834517ee3d74675430780ce01940de81c51416) (q (ReplayFast.packedGroup 6 0x3c943c88be907ee3d5429540cd8ed200ac297853101de1ed4213818109ce1e5498d8b110eb60fc203ec08f026a00ac03e8f250f2214ac7168c51172101f6370802b0a5e14c403e80ef0f6a4f140c0931b0f2a1b2c36886d509562c445d58505172a14e42c98be301324854106408f819a00ac1c081350e261e4414d875d172a0424370810b024a3afc34280551e6e058c0b881f317120b0c071817d0286436c61186af237e1a0c2248471011e24d47318e6f00be39c20b8cf3701be1c4c14d93a1142a08646618e150406270a0b1c0df0cae0e040858a970d2e0e7c1cc817d06de4b8480b8bc1126a39bc73d86331c4d049606687130bad033609a802b0f220e04149875d172a1a8c1cc836f0cae1b84092810b02c63c949de8f351e5a428436692450199058e01587910c06324209ac02b0a921514295802b0a8a152c38f813525a204d40848713024a00ac2a485450a961c6c37085fb029e28e42598163020a05c20b1c5690526177449a8e6319823d740d182071c2504d6015813517124ef40a58c92826b04d479b815d85f21b340b141358c060494015854b0a921c7c06f80e501d6052c1cf87830d3a41944d9817a824b09442eb409d8da212ac021850507a5019648f891308f2246201bc13503f22d92015c0650056335c34582c10e7900ae03286e100561c5404e81f3006e1944085850517120b0c82c884908a23bdc1928567015a070c0dd86b11416188411080170a62182c088812502b900de0f485d7013a00dc032820503760a44109823719ba00ac5058cdb002e1c5437082dd05122ffa148ccdd075e282a109c1e900aa027410e820519ba00dc0f4802b00ca3cdc50a80e909a2002461385ef0c9e1a044f484650f161772102c1e90bae00dc04e802b00ca070c0dd8213040a338411b8f3701d20b7438a86e1176e17bc36d8289862e0e62102c09d006e084c11b81bb038600ac10281e900ca34845db8a0b05120fec5908a1d13162b641b684a50abe3a82144c5a10e2a1b841df85f51abe06943274213813a06ec0e1802b00ca0b041098a0b04bf10340494213813a0b040dd81c3006e08140158065176e282c2d383bf0426092612680fc8427169c4bf83be840b06fc34341e9806e470c6fd81f4806f08142eb8037013a06fc10281e903560f043018b2113161d9450e4205806e019410282fd09a20942102c09d215607d60d5891f0f82246a01bc0370bae00dc0f48054806f0274015806521564f9c01b8f0105fa094436c86d705be03c426785170a52282c27b824d01fa0efc1fd81f481fb1da433f403780ca00ac04e822b006e336a04ec02b0e2a0194370809d164a3c0417e86d90d9a1b5c07e86510216416403484cf04a208143148738840b1944338940e81fb0274592802b131218b403282fd01e23c0416f86d70d9a1b64592871504a201a426884cf09ee25743138a0b01fa1da42ef83d881fb1b5c36c83bf0c7a464a04ec02b0e2a0194370809d0ca2042c07e84c709a6133417c86cd0dae0b8416f8f2d26da117c3b381758c520426084878281fb0274032802b0e2a194482c86e1021605d4100853101fa0ccc3388dcf01e24d3c83242018e1a0c1c3894175813a019401587150ca24164370810b02ea14c419980f101d21324100862920ca373a100c715023e2fdc314417580ca00ac38a809d0a0a194482c8f25006e428421c811f147205d41998f2d04e63b9449a820082eb194438a85050dc2042c38584c1099e0be436b8767034a05169bb8410823f0e0c87840c38e1a1c4c36684d105f1027604e8055018600ac032870d0e2637ec36682f9099e13dc08f40c3813a00ac38a8065018618b43138327028a13340ba40c38c5a02740618065005605143134201919623c44898cf1113507d648f89131232154448b41459eba168419385291472333c22987af07060e6405c8a9a8187180c032809d087200ac38a86e10caa06f40e28bbd0c5a189c9f3895d0b7a168437983271eba130450584cf281e197c2ef83bf233a030c441839f015a2d2a061c29d0ad2124c49a81f50186084c49a8569150e360c23c8a8a813b019401580370c5a02749d08a15023f247c459891b028a232a07ec5310e71027616e81051e6e00ac38a80650dc219540de8bbd080a1ce42d08a19144500de79b87150dc23cd437b84cf098a066c27b8c52805700ac59282fd00ca047c01b40998d2a500a034c6e11f3d00de032809900563c0436c8bbb0a52175a015c02b006e01a431f4037806e00ac032809901fa019c021854125122cfc246809c81fb0264034806501fa2eec36581639e5a015207ec09900ca01a4294809e80d300ac0d58065013200dc3708f37020a0b7413980690782132c2688f35013a4a241e991dd0586204c07183b306a21b6c0498317091208dc3c586030a9e16ec4128e8b123a24849c5891a811f31d46518c5d1952023c637409d8cae2db2034c099006e01940348bbb0d962edc51640698056026401b8f3704e61ec403282dd03561b8428b8529098a01a45c491dd0586038c2c6835101fa08dc35783170cbe1b6c48e8599013a2cac124409d813a2484373891a81fb026403280691e6e03a408885290a2e0b740d5860304420c8c371809c811f058c047409d923a49dc490406980ca0264294802b006e3cdc13987b1020a150437093a11472) (ReplayFast.packedGroup 6 0x7e42d18ee701160e7c62b83bd02ed000e02f80a30056029c32d8ba70a2e1c3c16f8069038a337403a82fd21920a1c06f82bb000610fc1fd8919102a2a242d689848317154c4ec406980561bd485586d900d21b5c053870f0dc22c5417086d90dea4bac5fa83ed16e20bf4855840b0882336a053d0ab06f2336a051c05f0056015479b810503162e1405181090a0a029c31440a380aa2c940c581bd170a00ac37e82dd020a3cdc37080a302f2029c62d825a814f1bf410981fa81470154592818b170a18b40de805f0cb600ac37e82dd020a3cdc37084a90a8e3d84074889d0bde277405391b718ae07b421182a506de07ac60f80a2831700ac02a82dd020a3cdc592805f0dc2062c0fa82c30a0a14cc766832687b3169c36a85ef0a66228a0fac3d903ea01521ecc05500561bf402f83d90a0a107c213c2dd16a1107e16e8b890c3a079420243d980aa0b740828b2500561b841ec8539039618b48ed89c708550fc624783bd815a10fa199c657201a3ac435642f7840e1262045c2a5011610fa053c19b13922ffc36d84130cb60ef421e405f80561b840538b251e6e041416e86fd00be1c3c7f580b9962a316c19182210bb63d6202fc02b014e1bf416e81051e6e2c94370805f165e02e417b93030a662c5462d8ed885ef00ac0538b251e6e041402f80b90dfa084e16e86e1162a316c2f640b985ba1bf43708b2f095203a4209405f814e041479b802b03f6017c05383f1164a00ac20f86fd05ba1b842548f61033618ac59281ab0426061c0f580b9139d084e59281051e6e03a43158f590426307c2f787a684273d640e5860d0c56309c13c82f70cf6216c199821288470c7c6218396883f00ac05381051e6e07ec16e89dd1ec108160048ac9040a1b9c79e916316910fc605383d907e110169ac831e87e3029c02f81f583ea2c921eccb2517c200aa053c7af0706029a1d8c06506370c6c10782031b910de667387ae86db24741a5c915210a244a19ec6f50e1a2a6c05c87ae86672da4664431b990e07dc64b405f80561b8402f86f50e1e3c948e0831b05ba2fc462d84b104b50c6e66d82b19e3e030e1c18ef70735017e015805f05860af40618b251e6e062e16e818b16a107ee16e86e10a6626ba0c5c6fd0dc212a44e441218df2418430040c380be0b0c04f40a39122230c0fd88ba80bf0e7c342802b09be0e143708ef7030e466419280950666145c29984a919b60bfc5928f37020a0b7437e8f61033613445a080e9099e27742f781210b560ee43c686830186094c2b583a11472180c11081f30696017c0518ca102ce062c158833d0e86341a158cdf51bde378c2258dec831737fc704818b1c05017e1b6805f05160ac43dc909521460c6a02fc3791c62017c71a4379932a063c00f8d0e86db0db414582b110c21ee471294491c410db671c8e33031638da1a5c1e326a61ffc4378f49124d0cf62708757200e0ac427e8c0c86670e641cf8ef700561b8466d8b251e6e041416e86fd064e3b34086831509524f6c20983b926250c9e37e8323032e107c0bc8fc3165e18c475643079f364cdc08742958a220d12144cc33286e1d7213ec5970b2202f454b8463092d084e4e889d3252e2752106d21f002e105a103c091059900de01b8c4a840b259488141f98df203d40bc8b150196176428a41e98e2a16840bd41a98ca21ac20bdcd0d11de006a0b8c459089e32d20a3c6f918c2145207dc7150ca23152061c10b25bd01f685f89ba805700ac03e8cef05f900ae03e802b01d640bc85a87eb00ad01f6015807d01f6051c2958b91052a00ac03e80c301f6051c29580eb02e203947c0817b0dee3fac1159155183228b20bdc02b00fa03ec0a381250a5505c645f8b90828f334c3c840fb805603ec0a38f810a8a060417e8b6b2635051e01580fb1f0203ac0a38b2516ce3dca0a3c02b01f604961c18b9081f700ac03e852b0a9203bc3c88b7305f24ec43698b9501f605f413e815681f7152407782f90da62e543c88cdd0f7e0e7a061c07d005614c45c8852f271a0e0a03ec0c31e6a0944193871300fa189c1158cda818700ac09280fb02c6175c02183d5002e0444061802b0702182c02a8f3700fa04942eb804301f6058c1ea801707621d745fb800905fe0e1417381711b1607cc19e87c90f523f5c3aa879b15a6051c6d34171824a175c021802b01f6058c1c0860b018601f4096851119ea096403b90d482c703bc61b40fb824a00ac04783cf12ce03bc07d895709ad050e12981a8826b330c7328da71b86009454c40b18926005c0588407025645da092c02b0702030c01581250f260a6c3ae8fff0ca601f42eb813500aa038c004895a826b030c01581250f260a6c3ae8fff0ca6152c764807d0a2201544ad93a114290496015807d024a06041a5837908c64ce424b412580561e4c14d807d0186033459086150bb9033624987fc818701f4316862301c6015204ed40b15d901f603e802b013a033466e8f25018614ac1e783d51c5a3e049358019075e32ec65c81f08187023c07780c316e6334c17c862125121b4ca0b40cd805614bc2988cd301de15240c08153276204aa04ec07d0056027479686c70d9a49ac17c80ef079d027603e802b019a049407780fb013a135a092c07d05360f3c3ae87aa819b01f4015808f8a92152c1e7407d805604d4047807d019a))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc04c809f0a72272419189c70256086409a8e15198639940a582030f56068a04fc02d00561bf416e81051e6e2c943708b890586107c0dd84050c820c9a04cc02b005a1bf402f810106de000c79b82dd020a2c94370809f039614e44e48629033a0c8c280809923ea2e5434e87de813f180c001802d271a14cca1b82dd00561bf4370805f164a06ac79b8b5d1712107c2578b2f02de052c28687ab0a9e05942b08bc50dd62b9a02fc02d020a0b740158003271a1b84592809f037a2e1479b80e5014e1ccc93c85a70c4e3fac02f409f805a041416e802b0dfa000c9c686e1143e3cdc0728b250172272429c90650daa0c8c97385011e6a50dc04f85111c2a4c646618e6500be080c0d1810f8ca6001205cc02d020a0b7401586fd00064e343708f3701ca2c940d582ff09be0e1417381f316ba2f841d088db165e3e342d38f110cf6017c3808feb020208ac110836f073e09140be80930892216c060833f0f921ea47d88fb90eaa0f7c05c84e11a250306571937115d102e664a9037194d017e33d94370a66027c004894c805b00ac05c802b0006017c36982f901de022c7f98f01005a4cf40538f5d0182189c15e87830292337a060c6cf0d8e1b441f6918f201a45ea016c02b0006017c36982f901de022c0758f010e361b1c38c87150da203048e08cf514721ebc0a4802d230e0832060c02b0006017c36982f901de022c7f98f010e361b1c38c87150da21ebc1838149005a337c5ed820d04560bdc223408b8a660a2202fc05f023e000c01580550eea017c3708d91079e3fcc053808b0032005c009862720c20fb410d90e308d6449c3d740a796b606f40e28b568117000c0158b5d037e4cf415a87e10032005c2578b730d9a022a04fc6e10c5a188c4778b5c80bf017c66d408b9dae08c461585e70c45017e015805f1fe6015202fc05f013e0b0c51c8003014e0be43e7819d011603ac83280df005606ac34e86a31ffe192402a891d174e145c1a540a7813e017c1618a391e3e1b5c36686d9029e022c015810f014e468c7f98533265230aa053c05f013e0b0c0a78003021e00ac1c186d90dc21b340d286d7212606ac14e86030d3a1a8c7ff8649041a2474489873b07fe00ba04fc05f0116424c001802b0dc2029c17c80e501d603040e5819d013e2e9c7f994310c4e048454d817d0f5d059656592551585030600182f901d6039484981ab00561b845ae822b11de3fcc00494370a6638545908ae7151e4e0457640a780be022c84986cd0dae0b8416f82f5184e03040e58a3905ee1e0401d8165014e10fc02a870d20a622cc3278193122624740f1869300ca2fba053c6cd014e017c84986cd0dae0b8417a80c105be072c01d81651472309c0f6d053180d065e5448bdf159d064e94e891482ef49d456541658006029c316862723262a6c0be861681831b3411580a78e1a0152045c0030a9203bc3c882f919ba058c1708b6702ad017e001802b0dc22dcc17e8f0116b6039436c86cd00be0b1c0458c2b0e1a0e0c3518bdc80bf000c78086cd0db20bf4075802b0dc20154386805f1f3e189c19e8bf480bf000c0158b5b0582017c045c3e90125017e0018f010d9a00ac5ad82fd00aa1c3416090ab0c062e9c28b82df049a1b5c36c829d0f5e05bc7cd80930a2a11a4238854f0c9e0efc1e0885b00be08fc033c69315d1017e02f8add03262a2a02fc68914621e8458c40038056000c767808b0da60be40608067170a017c15e878302123ecc0c1862902ca466433a887680cf030404586d31e020be4001802b1d9e019c1398cdf014e017a045c003005603045928f37020a022c1cf819702ee1b8408b86fd05ba06dc5f88c5b16a2005c2588323180608840f28eac836f148c29f887f0b61065e37e82dd0dc226445c2819717e2316c2588c030426096a0cbc9b90a7d05de0608b2500561bf416e8003011605dc19181971e6e0e641b780df020a3b3c37093a103ca06dc5f88017096228f445187bb0a2e08120dbc6e10a7e03a443f801a82ef00ac59286fd05ba1b840868c5b095214fc0cd8bfe811700ac06086fd05ba000c045839502ee040429f89911371022e060800300561b8404581778dfa0b740828f37164a1b8458a8c5b064608746218609084e159499f408b8a46150429f808b256a1c82060c003005602e676780548117148c2a0827c800700ac00186c70da60be4780808b01721c3c38681d718b62e7c191822103d61784060873e8173022c001802b0172019c15e87831f66028e056818680cf1b4c78082f904e6337c05186d31e020be4139871b0d8e1c6438a86d11472109c9d08cbb13fa105c9178067088d030e3638a368173000c02f808b00061b4c17c8f01007e2e1466a8cdf014f1b3c38a821d197608ac781834526320022051c6d305f23c0401f81bf19aa0b0c1a891dc8117000c36982f91e0200fc0158cdb212632ec02a870f018617c407a405f8c5a0a52016c0290e8a0d44849802c800700ac37080a30dea1c3c3868003164a3cdc08282dd0171000e051805f0006047c01586f523821eac387808b00561bd438791c116a20b8436c8f2505620e7c42583f106661d62045ccdd19ea3002001c02b01461bd438680030c4e1ebc1c1839900d30b040c340038056028c37a870d0e1e2e9c02f86e1014e000c17c8f01036e075c0e2817b03d2) (q (ReplayFast.packedGroup 6 0x4ef48e086cd05f203bc11f420d840a00cc10682d9079e03bc5df42d98f2244fa106c20d00660b6c99e81bf05b22dcc1e742db80660b6c66e83cf011e4ec407782e7825648ca16dc6030006083432f803305b23c040d5800d0fb6418c3598cfc85b31b6436b83bf16b90b1e2d38454855f257c28a420d841a00cc5ae8019055e504c23582190d0108360198b5d075e1e442358003041a14ac16342cf940a282484282b386b6280a106c6e11ed200cc5ae82b30006083419842b19f0e1c5420a420d87760ebc15886f50e2a0832159c2b308d6000c163c331277a1dcc34042b9a1561a02159c03316ba0ebc3c8852b0d9a00cc5ae83af0f220eec00b801908d63da420a863d185608fc855800483c709cc77685bb03c6434c1e28ac485631bd49504273959a2b4455183731511098e6de83911c5d096e31180090ef5030685680c0846b42b47778ac7159d086e33d885b1196376470f82631a2107e60f882348253093454e40fb962628ba06dc84d0d5102d6468937111a90206302895080a726fc1094033800602040168053016a00cc691822d04e500ce019808100fa00b405b80db016b0204016800300a604a4691822d035602dc05a80330dc20cc485580fb001a247c9b8891a81f703ec68441d191fa4dc447c4081810208143b993bd1699068e939858e8103020412d821a8103081401990ab0dc202042a18131034618842ff41a38dc200cc10280810a8604c40e8415d80060032098c71505b5020610280331d9e000c42185170102245448991a7122d02060018081037e04a41288330810300cc09480810f2e0be2040c12900661504001837d0dc203a407882b309aa068c1e983af010200a447981f90ade04c40ae895d277a1972098c10b062502060198541025203a415984d501e2068c4b380030dc20ac4040810b277a0572040c08102620ae44ae805f0cb90ae60ae805f8b2e164494a805e85671b645d842b18066080600181f99d9e0cc20d1c3cb0fa505765a381f8826f04dc2c9924f17d904de1fb81a2825300cc294820480bf093435f4033806606fc99e86d30db21b34133825b026d00ce100812905660574001837d168e0624158802d006641a486c80b514fe08b410f805f277a50dc6d989fb1509017e5a38bfb227e50dc30c805e8563000c5a382b9277a0ac215cc00306fa2d1c0c486e1001a0ae41ab87730cf609440e180f51e3a4b2437a82931b6e396c1f286630a410ae646b88ff13f2253a159c201047e04de0948137123e08f6331891c8403000c11e8201277a04a45a382b191fe0b645a3800d11ae33dc4a7413186fa0d5c09d8535080204c42df42959e021b348e0820484e71c4c198423d8252080400183310ee608f2100c0030a2e01542928917120223c448c83a9113504a638a8129267a06fc36c86cd04ce096c1008273052a015214cc49306fa0034489891500ca0f147254273952614ca12dc1bf057218749a0420182524cf436c82df0d3203c450581bf0d9a000c1be82e10dae19540c4820104b6044c2b482730ee61c44006893510b208a427482251b6a360c47b42678dc200b47a380b50055096e13383b507d20fb4159420182521a6432a8715099e2e52094c129040208fc9de8204847f14ac29986f52381080611f81c30402067417c81290ca606ec370829900aa1dcc0e180f501a2005c001837d04fa0a94149825a854b1bd413342998a5607a45a6419da5d6056c0ce4201825208141008621227d0a563b98b4c840304a4100427d964e2ed40d34201922a0194465891316aa226a094c1290e2a1944102895d0c4208020b9c715166d04a611f81bb0386282c74381730386000c00b81291086169c38a86e105ea1b6c371800d126a41fa139c37d0c1614c412dc00d045105ce001823f0376070c505801702e604a62778081001a0df40c48129195a226a0b9ca0b0b4e3a1c0d587150dc20bd40f486db0dea0024311837d031200346dd852126e205cc485423f80063c043668c2d23820cc2114c569126a396210dcb4d0433000c855833084270b3c9fb420580060cc20fdce9521a62c7a0fcc94f115224f4493881711ad07d62508b8c83c716ec5e983c515e1072e49e89451266252c49383db12a1068e92583be833b1b5c08092ea82cb42b45914005849a001209ac1050051047e233864e8163146c05841058e2a19ec123822b04520d12080c40b153903262d3864e81870f1458240b9a1a60352058ce811601027e93b809997a6251a02fca3f16463b8c54f402da172015c01982fc805709fc14386552695000e0158003069a01f41cf402b80060bf481788c6800700ac001802d164a041402f81810a8a3e0486780af16ce024c8aa85651ea9017e015802d00064e3479b8b2500be022c7f580990456027c15e869d01921a9c34280c314721d843358cbb0e9a0e5414c8ee90cf24d8c29a409f805a2c940158003271a017c0458feb1e6e026407281050456189c04f8259037a09dc00d840107da02c460783af264502c63a0871b0d9e137c39290e30cde02c43a6409f8e2a081c51c8539083232ea04cccdf02920e7a02fc003005a3cdc02f80990f4a1e3204cc05f005a3cdc01586fd05ba041459286e101322e9c8e08539139213c41914099805a00ac37e805f0202041416e8003271a1b8450f8f3701ca2c940968385286e) (ReplayFast.packedGroup 6 0x280438a8be0809b003416e8f0103563cdc06f80030c2a1b943848869104e16d45e986b90ea612ec026419d8006003416e8f01035618540ce86b30dce281c831419d8e123cf4434882712c6434c50341978b3617520c2c615220505ce329817282ff3eb42484163961a398a0afcaeb0cd22b9a0aec49b24750136513804d155d04de6228ec282270d9415140fd89a20102077c15f01f900ce01985a91db602b459e40c9951a39e2033c35f00cd02d62458ecb283e16a2047cbb504fa006416340419a4a010203ec5171652182a02fc1850b2d014e2cc9062805b287c01683ce80670ebc5f281ef15561062016c3d50d920c1a012c3c5158100360198003004a1b84006837d019200b408b86c70da600a45ae91c105f20ebc077852f189900b601280330a8a1b84006810b005a06ac00183310c424ef48e0824f0d9a0be406f851706d900be5818a0518822c02016c295001b00cc5ae802500fa3b3c00b805f00060df410c80330a8a044c016869905fa0be40ab81ab0da61b3438692cb044219740068435087609cc5f4812b03a21dfc01785371b0500b6012807d1d9e017c001837d043200cc2a280ef005a014c99e800d06ae4b2c32e80b50e261c3436586c9026e023c10683ad17d210fc0a48592826f10dc284408f8a2e006412a867b06fa04dc1e087db23ce023a09bc3bf07f624742cf891a816b000c1be80250066151403e8ecf005a0864029800d06ae1b8405a8be9165e0fdc385858e816b1b84019802500fa014c001837d0a8a3b3c016821900be4cf478081ab001a0d5c965865d0032095409b8017022602d40e8815d1e5a1b2c36486e312020efc1b28437034505767808221005e08ac99e85451d9e00b41ab92cb0cba03bc33d80030e1609940ae85811b0624e418183051afa18cc6c2415d8cf610fc0a4885b04c6240209bc545080e3e1c216817f0e16165a029c0250066151403e8ecf005a005c00c821900be000c17a813700a604ac78d8212826f009403e86cd0e1a180c796851700661b4c96582f50dae1b642a28ecf01de005c089805f00060df410c83cf026e19740a485830aaa24745438c49122901f610c805f0cf6000c5a3837d25ba096a02fc03316ba00cc0ae82f901de00941028f010e2a4b2c32983cf1d9e08640dd933d0b4e09242a2802d03861b84072805f0e26145c0f1402d805a01f486c8b3c80bf169c32983cf1d9e06ac301805f077e1b2c796851717cd017e32987150a8a3e1c206870b02fe017a0aec03316ba004c012854502c600cc10c802500060bf45b9815d04a2145c27280df0fb60cca0aec03304322d7400982df0c4605720b1c2f5037e0b840ce82e682bb07c443d40c984020096019802516b9019e1ad8a0c804b000c019802505b20cc2012c163004a00cc064821902ba255442d800306fa255400c80531cbe019c302891a82b7318c58140c9800605740b1802512aa00cc00c80530432180c0ad87db0192000c1be803300a6086c0368f470425023e56881971421014e0df8284804b086401283ad011e00cc3c8800306fa083401483b70032058c029815d04524cf40df81f8845309541144053804a0ee4019820d0032058c029408f800600cc0128163041a099c047800d09260df442d80651cad023e1dc801900a50096019802500060df414c8029054a1b8404742a58532009400c81630066000c3c88273267a0954152800d04510a962d182db0409023e04783cf01de1a6494d40c18fb60302139c6d9196508a61be849310b608a43ed8e571c9e387c1398ac7083a090450742678c3e08120fcc6cd04ce07e2114c00d04510a6601983af0f22000c1d7829884530df43ed885b04e63d945638e4e819306ac06040258032058c2d3802500a7191ca1280c8804b00941028033075e1e4402985170e221bd41494053804a058c2d3820505b600cc1d7879107761c540f18053267a06fc366826680a7000c02941e38f22006400181f9037e014e3ed833301be2efa012c1630b4e081416d83af07760e843018053004a08b41284025892600cc3c8800306fa07cc0068025045206ac0df87db03c508a617e82a5052500967298caf1ca23934012818f09be08a2029c20502c6169c16d83af00661e441dd83fb0006005c1be85170e160abc029869901be00341588333067a0cfc1ad8aa0867f17cc1e2934315510cf62498acd0dd2199472b433383ea09ca158cadf102a2b42157c02d0a5626fc90340538dc2169c20682050e160ac40b182db00660ebc3c883bb000614ac02982f505721c7c43682ae80a7005c00c8053240d0b6e30f91428573169c00c800482c700cc5ae803302c60834237801907720ae416d820523821bcc34142db88be2f2c22a42b982c6081423782b8841b0ed45ae416380060df4019820d05b600a41d28162831b1e7c5d48d0b0ffe3d120b1c2db041a00cc0c68163215619ea0b1c33319ba058c1ea8019002e0ecc09481bf12620b2c08143338c1e0c9e5ae83138b4e0c1e0ad8100831b000c1be82db005200cc106854b0dc204c47ff8b470cf62fec96e8307087600cc106854b000606345ae8155002e04aa183c0330f222d742d190e30a5a2b5411442db841a00cc16d830724d61b1c8e043078066000c1068b5d168e0ebc3c892dd05b6195c1be8533286e305c7ff42db80662d74205915685b3))) (q (ReplayFast.packedGroup 6 0x2e1416e8f37164a037c07281ab03762d7406691d3058e019c56a852d27461d1c3cf8569161a07d444487ff1cd22c0457e8af917a6170427f40cd879e0a4c29580cd0dee051467d40c38286017c01680030dc21514085800d170a0b7479b8b2501be03940d581d100ce030a0e8c6f70e1a051611092648287017c9c6800c80bf05140068b8503c64f5c02f81430dfa0b7437081b7164a2fc462d821f043a28f41a88b9e836f003416e8c5b064505160a2800d02861bf40d190fb04090516016805f0fb206dc001800d170a4e240a241b780be078c06f800d0286000c5c2884303ae06dc0d181c3040a03d410e822103dd06de016800d2712030a0bfc5ef02fd017e0a1870f03a200340a18003170a210c16e802d0dc23cdc06f81b700bd0746006814305ba1c540f18f6101d203c42f74143801a050c0e881f183e22c920e8c00d02861bdc0f1815f85ba03a493290fb0345050e001802d028600345c2884302bd05b62a081d10f15057e587815f02d90516421808a81871e7c3ff80fd15e6434c0614143828600340d1814503e31bdc0cec2dd18b643ec191414583c6068c0d58143001a2e140018843005a0674328802d001a2e140dd800310860b746928c5b03e23a740a2932123122b620f8c65106461b241268145828a11520cec0090f3e3bbc3ff8bd315e505fe38a93db0db60784743416d95b205762af88728287078c078800d01d217bc38a82dd0dc2068c0dd8e870db6003437b802d124100160f080048187030c57a40fd8f461e7c40487ff0b721ae42cd84bd1601022e77685b91836166c58f405f9222235c49388a912fa2512029c16902da165a026c4110c9900b60168b85001900e600d81790196143a016c003009a00b430e8c31001a1bec0f2937c805b00b40068615009a014c02f8039271a151c37e865705ba1b8479b80f101d2010486c91b101160f2c2228b251f1a0d14353822106a20c7a045c01b24fe07840f889a680833cdc0748547271a1bf416e800313020f2c93e8b25150608844da4039809a003430a802d00a6017c01c8041186a1fb48b440398dfa195c16e800300723cdc78089f501d605fc02b837f068a088418f40398a86195c00180391e6e03f469283188083003402f804d00a6195c30a82dd0e020104780823f1ffe022c1168c3e8083017c02680530cae00b4006823f00721b8438d8a4080733cdc6928041033a461c01c80f4807b3e3401e40db84422c9202fc04d00a600340ae938d0a8e195c01680030286122c0bf805f01b603c407e81910f61036e006938d009a122c32b802d02fe000c5cb80db152a1a0a0a1c053001a057401687010a620b7479b80e90426078493286c90376050a109c0f10fca110a0aec04d00a600b4380800304262b54245854302b9084e016800d05ba3c040d58615041b1b9404fc70910d2209c04f41f18d4e08c205ac191016a05fe162817e832301e4057817e80a7003416e80030dc206449c6884303e21bf40c28f3701d22c949518053075e00a443f41b78dfa14fc90581b700530dfc01441f183e200340c88517000600b49c6820d108618540d181bb03863a1c5dd83c127ea498c571420d9b7207c63728003001a06449c688430c2a3cf20c8c02d001a18540018191140a281c50482b30cd20f143f44191801a00b40d181ab0c2a07c20aec7010a2e4b0c960851b235a163c1b886690482153c7bd402d82ba068c0268715001a1c040168505040a088410e8327038606ec79b81ef01e900b60ae81a3038606ec006802d026a03a479b402d82ba068c0e1804d0e2a003430a82dd0e02000c370802d053614bc626832718b615a468e822106fe0c720aec1a3032200349c6815d040a013432887150c2a000c42190591b72440a0c8c00d034605740c88205838606ec38a82dd0dc21bf439983230b4e043493f41918e02003430a829b00061f6c881415d8346070c0dd804d0ca21c54006861505ba1a1400186e1043a088410f815d271a3a1c8e59059141606242d38f610db60c5c2b489351a3239146e28e5d198a007c146819082bb1b840d181c3001a0b7438a81bb02ba1ccc110821d009a1c042f781ef9e6e1b8416e87150e66169c328819d18aa0f620aec04d034606ec0e1815d0442003430a8701053614bc0c98e6483c73cdc006415d87a20f5c9b682c6826b17bc183801a809b000c00682dd02ba078c006815d03de0134592938d0006210c79b81bb01d21bf430a82dd0dc2014c148813517fd014e0d584a90a2e185416e84d50e36014c7b0420181d203c416e87150bde3d820f7c1a3038606ec0d5804d000600340ae938d1086185474387b70a2e2eec831859b148624fa0aec00d05ba000c370815d0df6079461887150b42115c5f589a882bb00340018615009a057437e82dd1e0206ac0f7896303f2281a0f7c00d05ba07bc30a8f01035607c20fcd37126ea2f3a0f8d0ad20c6166c4a341ef8e2a0134006861505ba000c370815d034606ec0e187330b4e2d743708003001a1854026815d05ba1c540d181bb03861ccc2cc8003108606ac006861520c5067606888a282bb1c0496192c10cfa146c963866502b9013600682dd000601340ce81e38df6079461887150b424f6a0e8d29500bd06fe5cb80f1060e110c0f0862310f5068e592800c809b003416e80031e0201340f291db1862) (q (ReplayFast.packedGroup 6 0x1c5c3e381450a2e028c15782c303663fec83183c10d760bcc06f8b9b07320dbc49a907c855f0abc37291dd06de4652157c07f001a29320a2cb2b055e0d740a24229851e3e3a0a2cf4910d2003411482c51e9221c441082af001a01fc0a285070aa6431a162c07f04da0abc0068856855f2cac88142958ca20a52151c1b3271d0a5630e8736851b0ad432a91ae81070ad40418230830b2afc28f8ac2814701fc380943701460d7414940a3830a028a09bc00d0c2a04da136c21d08ed0516006851281470514051807f001a0cb459d88f5101615e20a2c0a3001a0a54006807f0b9a04de372813681472cac051828d014601fc19688f52205028e595800d00fe051442b8b89014611da0a2c00d00fe173488141378e1221a40a291e5045101fe5908b25054601fc13686150dca0b1419c88b5112223041b587a310fa1d1c4048829178644940db932f078a038409b426da7fa23ac42b88c5115a237c44a8717054206bc03187b304d901fe1518b210e020a945908b25058a215c157807f0a820a8c30a91030a2e1854380889b1226232c142806303661b2c36886d50db23404a0393da858b2c8459288dc855f2c84592861510ae0aba151cb21164a0a8c0b042b3904e2e0a151cb210566185459282a310ae237446581b313350ace27184770f06060c049807b091200445ba8a3504ad0ac645688e71a662312157c8dd10fa232c41481931ff50a9615a8813054a219411842a5856a00c402b8c7121de09fa151c2c30c3a4efa14cc52316890a563088b3a8527003446e428d865a0dac44b428985ae1462142c4d713c20d3c26a427d801a1a2a13dc01715c1068e2d281a28203169c080426789561f42132c7770c59098e277890684bf1c543b3421181ce084212dc60727f5036e06d895884ab0af454042518f962d62124c2210aa909067b9827b256d08161028a5884534ccc4b6422787821cd210ec0a30f0508064138200836f1b7c0db421b8e2a1684511825f16b1086636f85491745084e62386251b99081653783e114c106de38a86551779065652b83c514bd01fe8da8195036e01fa100c3c505e107ee37e810d0962494a0f8d221067200ca0f7c6d50d9e2c220f1d12511d10746954920b08e5070e2a4800f01da055a0dfc64b1ee506ee0c085451e8106de2a085930b2e148c94a41a385c60e3a0bdc17b00361b641f68514833b15b495e84710d5905fe2548b9913c205fa0cdcef7064a50020c8ceaf08b612a4291817f81b2228c0794165a65e147c21785cc82c34ff446e40cf819e23020afc2b5048d0516999896e814b0a3c05281611ed9050e9138a4c826b060c51a41179d02298207dc7150fa903d607282dd0dc206f43e78bff0e4e183a078c54b0261038e43f806681bb4b9c19140db801a1b844b040c3824e0372060c5a1281d02d645792ce80cf066c59c403b80762d9a02fc4a71e2901060258f01037a282a019c8bb0a3a22e2016cafd078a2bba006c00d006600b416e80030df22fca01ec0f1121900ce01680e3001900b6016800d1fd600b401986f5007a000c02f800d05ba2c948e08b85064e06ac3018221063e0dbc060403d8346003401e802d00661bd40ce403d805a1c3c019c02d0066003416e8f37164a03940e84033801a078c020803d0065010601686f702bd00f6016800d1e6a14a40f84033805a1bdc29581b701b633ea017c543026100b602f80030dc200cc2a58041005e003416e8f37164a1bf407581bb005a195c03389e50a66050c1448733165e00f48b284870ad5019e02f8b2505ba000c07a89b4805b000c01680b5001a2c940d58b8500ce030a05ac033001a2e14193805e805f010402f8033005a000c0068b851e6e2c9406f80eb01ca06ac0dd8135016a03ec56a806703ea00ba07dc6571e6e039459282dd13ea03d43639264816b0c2c05a8abd147e2c8c5878371044d02d605a8a0d156e2aec8698241175e499a05ac30b016a03ec58f8b0f06e2442207dd0d3104a3a2c96340b586e218ec9b88241163d010602f8bd7006700cc020800d05ba000c045cc5b06fe2e7a020c0330116000c0068b85005a017c02081e301be068c0e180b515aa03ea05ac6570a8602d207dc843005e24441b88b8d23521af407d40418066022c0068b8500be00b400186e10e2a045c56a8843031214b42b48b0d1b8224441c68b0f20fd00ce0458033028a003402f8b8513e201020a2c1e301e203a4019800d0dfa0b74370817e8067078c0d181c3037605140068b850116017c2a386570006059424581910066111a0b2c531042505160068b8500be0b740f180e901e204d400c92a281eb087411085628117000c0068b85108600b404581a30356030e43e88290012030a066c1ab20c5030e0fd81648117003416e80030116078c10081a303861bf407a80cb01630dfc190408b800600345c2802d03c6022c06f884312a221f479c88051d1602c423091488117017c0068b8501d203c42f78135037606fa02fc05f001a0b7479b8b2501ca022c0e88ba70006003402f8b251e6e022c5c2938d018606ac06f8517059e03347f54143843e26d2066c1ab0c0608d2045c0c3001a2e1402f8b2503564e340168003011500be558802e81171f64033808a8187017c37087150186003416e8f37164a03ac07281bb0bde1cca061c05f005a000c0a180c3001a) (ReplayFast.packedGroup 6 0x12bc1f691b3201a048208dc1b90c46079437e91db1f3a1b140bb40a98e0214cca1b814880a3007c05c87010c46079415a86df0952046c0dc81c10152014478682fd033a13e4086812120c20124240821080a3188c36f84a9023607040dc800d00a2099608685c302e303cc27740a981721c04311801f0dbe12a4054811b83ca0ad431c82310e3219547a3842b04ae09fa054c493003e02e425487010c4607942de82b50dfa07cc17f81b9038208b40ce810d20c2170c1f68265201a0a1438a811b0e9a1b04335812b073a1d7c12b817101521e648d542858dbe279c1cc419d83721b7c31181e50dfa476c7ce86d302ef0b940bb40518dbe188c0f286fd23b63e7436982e500a24b8a0bbc6230382170c028c17b07da4034132401f803e05dc00f805100ee196c00687010a6202e415a91811e1a06e40e082fd030b011c12b4051803e01440bbcadb0171014605c82b500a2061432c8783033a05bc0bb42558d8613ea0bbc3cf0e0214c46dc86151e9221c441089351cc615f40bb41858e0214c46dc814989260f3c0c980651cc1014605c82b50e0214c400f80510f0613741d581491f65014600f87010a6236e430a86230df6079413684dd06de03b46118f9d07f201441e983ad26f61802060c00d21d5007e00686150e0202e400f865b030a1bec0a181e50c7206ac12a826d017f1c0414d865b017e1c0414d9317018109b60f286fb26fe2b9408842558cb6079431c822d0df60c0c0a185bd056a07cc17f86df040206dc5de8b53048e221409d874d0d8219ac12b93c701521dac3cc904d02ce1d7a100c65b03ca18e429882670df60c0c0f281c11d0e4b8c4c68c2323b5061632d86150e02188c878836f13e2476432f818505363d420c2c65b23b20ad41c281f304b22d0c0b98fb31f5a04047a38edd02761d343af86c10cd6059c158401f8172003430a870105fe01540d58221045a007c2de86fb0286061414d80d510262d4c1b782010caa263c06040d580aa06ac30a80d4830b003402a81c103720ad41c281f304b206140db854116a60dbc102851704473a1c142420580aa06ac100d38f0a2644344ba41858e0236e429889350ad2384c71f8cc10516028485b82a8803f01541168221037202e430a87010c4619643c190f106de007c0c2881304aa024c12b848902690616380829b1dee0c94339401f8f06196402a81b9056a07cc12c801f036e204c12b8254803f1a143808db90a62067477b89352332384c71f8cc11a2a0a2c00f8fec826f3b4c1cf41018442308427140d5826e4e3a05fd38f04da25d205cc00d20ed02962a381010796102c13a8444811b00340468f4910d20294102830d174a0bc40ca40a5904e0be2046c00d03e61c140c285cd01aa2ad4332859b014a24ac1e28201011a20cc42888890baa45648a49105052e02fa052c0d50cca11e41118d95104e0bac05c4059801a1c0456a8f4910e220844338e8b10de1d244348753104e07cc18c820500b202941828a5686331c0456a82f9a2060bac1768bd305f224b2186ca6105e2297a09cc6e50c2a1c0456a870910e220844338e8b10d21d4c881830d027223ac30a83050a0d0c36175830c827329b45338a5f12e6156409c8bd0861b1d4c4138bd30b6a1d1c35c836b05da12ec4cb4305a4860bc209bc30506ba04da183c2ed05f10c161b085f8849305241244303802a0b8c0f0926480db194c76d864700da3b72023c0770ca646042a5804724990bf613392d885f31b947a48f3d0e9621a417586b917910bd643e91ff20c50bc67a4886f0e92203c43488270dca166c5e98ff7242e458c33285d50ba611fc82184f285c30f2415490070fb9011e0be865b00ee460404984090c1e011c85e895522610b7e163841285b7195c78b42d98ca615ac8069408859f15dc3a842c78032460a158c28b26dd029686385e5027e2e1c22e80a48453431c5c385e5027e1574114405994ca297402c8a54837f06ec0df812a855f3a6c7b1428d9e92219c74586e517724d3460a426d8dca3d2479e886f0852144a0bacbd30aea209209acb75026a1e0a0a1c61d02110226481833b116901fe548889880ab0154592807e80ab41d402a890080ff015445780550e0200341ac4055851a015459287f080ab015403f828d164a0abc04486150672294419c87010c5a124c0a18bad0412377a044c2af067201fc1468b2504da291c1468615164a0abc19c817510fa20a44f5896b035e4f8404485c511d10abe02a88b28527295419c89d682eb015403f870105260a3459281750c2a09641c282b1055e0ce430a8747220629441118a4e855f096430a8747070a0abc4e94223911221441119216855f222442882ae858b166c414883122e62f4a158c74710a22224158833911c90ac64ef82af858e22f2149c055051a2c9430a887d10520ac419c88ab061a22f2146c055121d051600687f0814706cc8314055828a1c1c489829300aa0dac44d4055851a0b140518701055e1d1c42882b5123e01541bb81e5123a08c40188c70851b028c38082af0c460ad41468239046600c429e42c78cca485c8829149250635fa051c00d10ae244c03f82c5001a0abc0a280a30e8e21443d187f50a2e019448f8db91136232c6ca9217084a0ddc254865f12360fec48e878705090b1603f8918855f01fc136800d10ae232c03f879f0ffe)))) (q (q (ReplayFast.packedGroup 6 0x41dc084806b0e020a0410988b280d7016400f803d0472302432a82571e8e09fa033c05920ee007c084861500aa019c14e82b5019e02342cd866522b22144429882710d616cc7a483c10a2e07c442e816480cf41dc00f81090c2a019c067808d00d6059406284df05e101ae00f90770212019c067870100b2015432d82810426023430a854700d6137c05682f080d719940f882f11d1a15644e6406780b2015432d8287003e2cb202cd077003e0424033806b056a0162035c1ab0c2a033c163808d055e145c0f881650dfa12a42a489e100d501660339077003e06e402c8f0d030a3c340e081b90c2a1c0417e85310dbe152c32d81c103720424044809f0192170a04fc65b014a095a02cc01f20ee042403381ab070a096430a80590dbe152405c87190caa0e6404f86fd0952031c26a92530622038a063c5170419027e0d586e5013d02e6033861504b241dc00f8109070a01642a486df021218540448b52812f124c6dc80651ce5019e00f9077021202e415a801f20ee042405c8067012e03dc062839f02123bdc34080c716a50326086942a818f06e40c38bf90166095c11b8955062a0c3c2e184b10185031600f9077021204e204bd07700ce007c08480b90c2a025c2a386df0cb6070404482650dfa0c84a15876d09dd025e033801f012e0e7c83b40978e02106c12c86151dee024c03780b31b7214c468b809719850226082872080cf007c83b8109017207040dc838504b2185404480590e321c7438f865507320e7c0c380b31d0e08dc18b830f0db6019c0ff83b30e6902e60d58615019e211404682af0a2e07c437e816501631b7c5cc8b9b09521c6c02185d0811b22f419c88e6811341dc00f8109070a096430a808900b3016426f808c8113007c83b80b101120e7a056c51702fd00a636f81c1035616d40148599216502260e080ad038206e4141830904ae42fc11b83990dfa3a1c36f8721062a0c3c0448f6101f6049c3fc85c88163007c83b80b1073d02b6056807a81630424058409f9b72027a058cef70d02031c30a8701092636e429886190191022e20383eb04e501362d089870099022637e827b22fa494a035d2e303f1014e0f2848310f64b8c03585c2807b07840dc8232806701c40e14029835606e40e082270b75007e01e80030e02007c019803d00a618a40628b25037a0b7437081c503d21b940d58f370c2a00a4045854501ca2d5c0e383ed0112122c4984089879e022487181332496493c5c9408b85ba022a014c659164a06f429f9059052200a2029c03d0e021b8401980c50cb209f4029938d183a4ada029c0d1007a1c045928f3700a614bc14d80b880a7034401e86fb018a00cc32c86e5164a06f40e28f3705ba1b8430a854114164164074810b24ca095c2f08053079621dc13b87b080a7150432c80b10a2e05b402986a7050502c641d8f3c807f1bec16e8c5b016100f600f8701066e00cc08d80c50f06060c04984890cea2dd2019c121000600cc37e812105ba3c040de81ab1e6e00fc38086e1003e1854372803d01a207a4a1b853304fa04cc05c875d01ea0222099d277125d01fe37e82dd1e02316c7ac8322807b1c0416e8f01035600fc3708615271a03a403f862903d209f401e8189027614d41f28133215900ce38080c5024200cc2968ad505ba3c040de81ab1e6e00fc06f86590c2a1b947a4927710d21d4c06886fb017209f40728b57038e1d7493287270bc2191c7408ace80670484001812105ba3c0479b803f037a282c9c686e1003e1c0401980d1143214c413e875c806700cc19d8aa68243031400f86150e020cdc3c190f102de0dbc372813502924cbc0b287fb1e923d44438865f10422dd423a89f1024105261b782bd0c2a1c04254862902922dd405d8187202e0eac36789f11306140c8c741498cbe177c80691751ea104d6380833721e20dbc0f889350ac10486415829282371c0431440d18e02007c31440c5803e1c04316405182ca3d244348753104e4cbc37287fb00a23cf417588de81730b7437086fb18b62fc48ed80d10bb6087c3ae86da80a34cbc149905b0b6a1ae425d82ed11bd007e30a801f00a2031432c80b9102643c41b78093091215948ec81350cbe0e2408091330c72170c2578f290a2e3d42062c051003e1854380862303ca02e44098b5306de031432d85430c72070404991550aca0fbc2c791330242145c9bd40c5856a3e04409800d0e020a6415283cf03820794049856507de44cc83085c30242438c4c7915680d704348ed405181720ad4028806b018a11dc081821c818b196487889f123b2197c1b7861d056a1854380822d018a50dc7a840c58f0614140b98cdf1f5a01dc0c3406b817201443c18659056a046c02a84e308ee18e403580c5155a0954080411b80a2187400f80b90e020524299827b0f06196437e86150b8612bc08d83a701260fa428591b3201a476208dc701286e43c41b787830cb23bdc192811a829302e40288659029201542718639018a0eaa0a4c0b900a2007c25486df21e21e0c30e86590d0a0ad437e81f304b2185417f81b9038208841168149021a0c4407d819b04ae0eac360866b02be19b485e8fe50f32156c156414989521b7c1b792531292145c599888102374dec8ec40518172007c380862303ca0144a1b85330152196c31c81c1045a1d7408d810d0b86) (q (ReplayFast.packedGroup 6 0x46a050ccc71bc236346d48e4701420d02024c70f0dee13bc02492e3259a0c8c1ca89b082371cd40398156820b00243118d6680db194c7c08f1712464554204806d1ea903d60db817301ad03be1d380570e1e1bdc1818e87001a13dc0e787f71e6a08c407a824d12464f1407780e70bde006c206821081eb077c9d882e681c71ef411840e182220c8206bc3a7037d035629183810321032e33180ca81831bdc36e86d50db226a2056c0c123a6068448d891f0c0a1bac33280ad1201032e376815c8137026c476405985ca032c02c40d186ba0d7c4fb40a396022c145318a290b36181405140cf8e2e1f1c064ca53143a262c0d980e104b9031e24f8a44818b187469040358df6079401a40bf8146286a05cc81d11120292058c559056d02b63cf835519f902a63328d94814b156451d8a78813f1bb42ac92492341026e83182ef1719025e8f78a62811b035c23c92aa81134fd450b920d149d01f603a9293124901d656283c5159901c6696879b1a3d01ae0dc824a80bb3bbc9fa82ef14ed01563cf87ff17a60bd453b405195ce1e7c3ff92af17a501363968a6a80730e3453c401f80a2000c46e803900a201ac28b8381009a007c42b87050c2a1e8c43e880900aa50a446684a105ea12f417485af1069015630a81b3241a0bd425b8914809b014401c801f0c2a01ac02685170702072402a805d0a821b7c42b8067215a04c40f1404d80a200e400f806b0a2e0e0402688570a8218540218071119e0dec449406783664982021c8e306f6225201cc0510006010c9188039003e185403388c48073010c00f861500722334183910280e306cc906928105e9010e46e804300e2007c42b88cb0672145c36f86150366483417a90630782037c12d859909b22e6c36586d10db226a403a893f03ca07c203ac51d1486079445c4043808601c6038801f119501c603588dd0a2e18541b481b3241a1d8c17a406b803e185403589eb06ba440a035c61500cf0d7c881405d918a0ce4455405983ca476a029c2eb05da3d2a028c90120ee00344ff404d8dfa116c75780f305ca043419181e5032100f6413820b23e23fea01cc369054500d630e937c805729d4474401f803e000c00f800d13fe240200fc16120ee00ac00f8109070a18540f982b5102600f45a98f8106de00d432d865500aa46f412b81ab007203dc02686370dca49b47da404d85fe353c6a4800109fa1ee484a90a3206e351410f84e118d500e630a907700562d4c1b780350caa007c084865b056a3e04102851700aa070438f803d044500d683b82b5073e007c01a8d21217e4efa01ac02b20ee0ad47c08615003e00d407b8b5306de00f44098109009a095c33d82811696091c0d585430e4200e45c0404da0ee0ad400f8b31005641dc15a8f810c2a007c01a80f716a60dbc08481ab00722e045d18543079e064c6ab40398c6e4dc40cf4035856a0e7c5a986df177a0d147a38802805741dc30a802b056a00d401c865b00a100e683b802b056a00d40b2801f0212033c14e80590df6185460a81e3130e4cfa01ad07700560ad401a8549003e0424067829d0c2a1c0410c81e30b3a198c60a915900fa0acc4284035a0ee00ac15a8039006a0594021c615011100e632d827900a900d636f801f20ee042401582b5019e0aec02c86fb0c2a1b9401a84a9008601542a3805d068a10ac02681e3051a10a43318517111a1ca4639826713c2153c01c404d8a8e1bec2d089870b0a027a021c4a90dbe0a7437d8615058e21141a6826f01620d1428b842b182a07340f18107009900d600f9077021200ac15a80cf053a016437d861503e23d2460a886f03c61d242d091590cbe2d643b485f6805718540338035005601440818f0d214a0b1c0cc8c0b0036010c41b402b806a41dc372801f0212033c03380590df6185436f854900a61c6432a8399073e078c1b7828d24da145c0f881ab173212a4122802a80a7019c36f803520ee007c02c861500a612a40358281050e448c038877d068a10ac12b898f043501ae25486df0df642947db834508560b7c0e680432789014e01a801f00d500d683b806700b2007c0848075006a196c054403580ea4efc690803504b2014c0f281f30b7a0e1430a870105fe2b542968c3f187a390470a828b03ba428c3dc82a91f7a026c6e18aad1a2d01d69df8d21006a042430a870100a614c4100809680cf1854033807502ca02263f8910280eb007c02c93bf1a4200d4029801f00b241dc9df81ab0212079403386fb0c2a1c041368ad5017e0352033c05920ee007c084861500ce033c37280750cb619541cc805503c60dbc15f4075803e41dc02c80670dbe185404484a9011a0154140828700ea1df41a2842b013e168412b409f89521b7c96d817125f1023625486e50dbe1bec30a81ab058e21140588fb70a2e0d1493b842b03c607344c3810708220e6498b8b588113007c83b805900ce01ae30a81f10e0224d42b485311cf1019e09b8d2080b3007c83b81090c2a016414e82b5019e0234373806702ca1c2443787490cca4562033d07700b20ad4046859b003e0424067829d00ce185438085490cca45644288853104e21ac2d98f49078201f202cc06700b241dc00f81090c2a040c03580cf011a1b9c02886650a92022432a8399073e078c1b7910d2212145c0f8823b16ee2e62044c059003e) (ReplayFast.packedGroup 6 0x1f677790630b3601d203cc603001a01e41b7874711120224492910500e901e6301800d07320a743a388510112249491c807480d70bbc4c9402180ca376a002c023001a03dc01380ad003e00142ca8021286e14cc04e84931ac101a602a80fd27de0f1477f4021801a165437e80f70e2a194c010803503ca1684a1b853316fa4b6c49980cf056a01ac31c839703820b640f4831102f500d6006859501ee00d2022c87d0f8605243d1880900aa3a0446990dc8043194c006859501ee137c38a862f03e63bdc02285bd03ca1684a1b853322ba2df46b08d4325b601a412c8639107242fc2e18d4718ce0e841f682750042063c6ad40698e2a16845be92db024634ac0f28d431dee45746b085bd02de194c00681f3062621f43e1814910f2153c0b3844f00f201a476985c7046d01e617f8395030e353404a900a80d31bf438a920f25aa097c0d281ec808b3bdc329800d0b2a03dc3408955008a01260c38c290382170c97184b1021a030a022c0a3034e1e8c43e83fb10321f0c29d8148806b50dc2998104800b008c00680f7015a42ac002804f008a0f3c1cd836f00fa00d424980651aa10116329839b06de3cd428b8feb0c0642ac006839f053a0b044918409034e197c16580451872067a022c653034e197c022843f00f2004409485990e8e1e8c42888090d2202fc08b404586260f041ea8011110e04a2002c0ad2156008c00680f7070a07cc77b868122ba00141e7806906de0e542b5812700fa00d46a88d4b1a4e35646aa81670e85001605690ab1dee1a047f586030dba009c38a80230ca625541f98049072a1c842b58187233244cc05980050b8631c2002c6531dee1a0400680f7034e10c400285990bde033402240058ca6043c0028c25046101466b18d5d18d235541d18021031d012603480ac806b18dc8a6819e80531f641a34027804602b441e8ad5003e01245868027171200a401a81ca8053152c3d1880910320dd44994027809215a441e8ad50a5a2c3461d812d0e2a0e140f9817d01420b0c328810b146a2ab471f814b1cf63454147802900a2009c12c901a814301240b78569107a2b542968b0d187603c401a815c809320f42968ad5001a03dc2ca856900532c346b24023809202b40b6870f01da1bdc7f591d3004600a41cf82b5044a197409a8161064500a6056816d2156474c024849301561c3c2b480ed0cf6008c1d3809303a2152437b830304ae3fac1c2800d03e6007c17f8395048e2ccc32e80330e6a037c07381690492499413f82d3035600a45838a8d0c8a1f148694029892603ba011c049015a05b47f5802907161c3c8e98feb070a07cc00f82ff073e08ac0114029815a02ac0b6870f01da474c02490ab0cf61bdc18182571fd6180c79a800d003e0bfc1ca8ef7030e466412380b301424f3413f8eed0051028633d8395048e15a436f838503e6197439084cf126a055c1108493068601943d48e3d1ac6383c65f875504e101262a380ad02da1bdc387830301da02ac7f58f3523a642ac1c2800d03e6007c17f813902362dec050839f056a0894115804901ce308c09589350ad20d0c3e48fd701f2234c46e40a1874e2dec02b85690cf60c0c12b86df03e60bfc1ca82471e1a044406d80e3061e1b6c78e812b126a19ec42d80a0827303b4056816d215602ac38786f706063fac36f8385001a07cc00f82ff02ca049c2d58171056a08ac1178071184624d409c4071824e15a403884210f9905c685591d31e6a1bdc3878303024e05c41cf40718ad20d0c49a80430f923f5c03882ef01f105c600681650cf61b7c1ca8ef722ba46641238419087e04441e684c303be4b8c13140ab82da02ac05641578ad205c2088c1111e3a1f32076c16d27ce03b209cc56906861f247eb80f911a6010a07ccd970f3635ba076c0ed02da1bdc056870f06063fac30191d3215602ac1b780f9073e3bdc0c39199016604e463881ab02ae418c359907e82af2c1c9b88a8c82731a042b48603070a00340f9801f05fe093409c871f02ae308c06c8c131f3a08840b8c93509260d0c03287a91c7a37742e58cbe82af05c40ab84da82e31b542558c1282af0f047d488870c9d03e61c281f3003e0bfc1ca822b045e008a077c34300ca1f247118b351c1d008e2b48493126a0d0c03287a91b7e377465f8755004502ae7f580ab0e1e04ca076c16d0dee02b438783031e6a00342a487f7074e13dc0b8836f049a03e4076849d0daa24d4077865f0c9e0fec75040ef8e8e222439740ed8e1e05c42a486f721561b7c9e280ed01ce03bc18780fa81f34ec483680f902ad05c67f580ab026505b600f892082cb036427741618da62cca0aec74710f2222458d9149162d05265388a3303661c8a09cc681034e0ae420840518ca2024c51a912d034d00d601a813880130034004805080d30e64034839a80d70b8c03541398ad22c34249809d0c1614c473841358a923dbc0888c23095a48fc9e24133a59a48a206acecf0dee3fac85586dd1f022e441d382b5044a40ac4918f73037e12140398f5508d211b465d92b7018210ec06a8f9d163a0c8a06ac6dd02223c744f34059801a0354757845b00b203ca098c4ef11f504867168f81056a094c7b9892301ae45547aa93c708da048418580090c4638ac6798aea82431bec0f286010daa3c5c1f3843b16f1046e25684c3098a))) (q (q (ReplayFast.packedGroup 6 0x474c0068b8923ba0344381817d06de050c0848a7d0cb206040498009020218e40d580131d2a2094745801325ae19a41ae8a7680270d744744009858604540a191d30e2a28d427d83ab16ea0b6c2d385ef047e50dc1ea92e10fb209ec0b14007800e00140069086800f0014006801f000e004c00f8005000e002400680d50fe1002600680090027034415a8f810e0500260068f350046215c027858909ed001e002800d003e001c0048013001a42ac7f58f350cf6013c301851700ba05bc1ae8a51149a489c2bf881f0e9200ac3474009801a002400f801391da0d740024009800e195438a8259000a0e1400681f321563fac79a84f7009e180c28b835d028a1fdc1d38b33029a024c6388449035600244168827104221445268a510452291a004cbd3032a16ea003c005001a1fca002c005003e001a002c0ad000a003400f8013001206045c88545074e013c1b78f3921121fbc01280df02a604649ae806b00da06fa012c181009e003479c87ef10fa1f0c3d188090702145c012806b01ea01b402a8034804b3ce4844887d0f861e8c40483a717220dbc1c085170302013c9ae825d023206cc0dd806d02423a045144009802602b4002800d003e00245a9836f004a16544a88059036e1d1c79c88892112009c016811d009900b608e935c804f268c908899c804b007c0568005002600245a9804f02de0dbc006887d1e721f0c8448025027a25e2012c2b504ba26840d5823b0502196c15240098026007c0348013003e02b4002800d0e2a009c06f85951d5e1b7c004887d0df607942d08829060626a436c8b79272a21d4301802505de23b2013c013004e007c006887d0f86032401a40278026007c0568005001a00b443e87c314a61c540f286df00b2168437d89a905a60bcc0d98026805b004c00f8008804f25a41bd8a2e804b1c5437d81e50b424f6c36c86df08ae0164181800d0b760f045bc80d90826190c11882c1049a2f544c7860080270014056801301aa008e0c0804f0fee035a009c6f7000a3b3c18180ad1e6a14a428b8feb0c0642ac36e800d00460ad45a9804f10260dbc0b785890b0616340498ba30cf6095c02e815f0e8e08d444481ab04fe0184018807b0462004c18785ab07ea1b6c239849d07f6009431b9105033d00963d18785004e05045c6892510362662011c005015a3cd42948feb0c0642ac1c2800d003e008c31b819f0e8e1994375887d106633f4414804880473cd429485171fd6180c76790ab001a008c01291a9005e2b5c8f18a4a804b011401640239e6a145c7678023005246a40128ba8805f46a450940239e6a14a40068feb0c0642ac014807d00462842014c6dd005d008e0d98a48800b007c0028007a3a62482002c0ad000e0014011801f005201d443e8829008e06ac03c8933010212dc60d894e810321f44148f4501be06348d283c1106e249a03cc1ab10fa1f0c006872300f207d412e90dc80f309745314047856a040c0234075805202b40028023001a42ac7f58f3516a619ec301851706de017403a874700fa214417788e9149a293c52892270cc101d63a38027111201d442d8c2e8053001400f802900d33ce43f7806880d723a453d835313ed01a64a7895106a6235a02ac4bf14b60f1474f915e80932f4c035819680533cd428b8feb0c0642ac0028023001a00a443e8829009242b404c404985de229447489eb1d222942016c8e914c2297c74889ec8053180c00681f305fe21f43a380271062222402483c707862e3435c86b50946216c83188a50e560ff42ea4007800a02b401682c3000e1e0c32c8ef723323dfa003c02d015a0b0c00381370189001e011800d003e00b48e98595015a03dc0038028806b298c4a08a28800f195c16191d3001a001c30189f10d61001e2ca8006805b008c00f803500aa02b400f8023000a00d401680471fd6013c3018ef7012646640598089010500b60168055a156011a016c00d00aa16540164055801a3fac79a86030a2e015431b9429033e08d474881b311d101560138049158e24941e2914104c2283a01ac023001a03dc00280ad003e01542ca806904b20ad432d80350a6650dc0f285bd070a07cc17f8b7d16fe350c6a6828b03ba428c3dc82a91f7a025469a806f90961c82034c005004602b400f800d00aa14cc2ca80f7286e033c0ad82531a8d015600690ab1fd63cd4301867b00ba015431b9429033e3a447da40558a2e015202ec2b516a6057c32d895d009e3dfc037884a80ab1e8c4048e8100932924022c2f503662842013cba924c64fd457f4005804602b400f8027000a474c16186510a6601141d38b89146a1ab44f8809313063ac48b284fa808b474c00680f70b2a0114014d4370a6600a2022d1d3286e00342ca80f70a662df437e8715008a43c43c180491dee15ac25785a713ce143a022d1d3001a16548e98651052a0b0c00680070c0606a45ce848f1469001e02a8045012d001605680050046007c03c8007008f50dc29987d9079e02742498e60805b21f4414806925664a643028789005a02340544007815a0014011802700f2007c0068047000e24cc4a580811296166c02e84b7096a026a023c6530a6607ec0958f19131e024c2048b58800f02b4011800500f2007c00680470146001c02240798e2a1b748558feb0fee180c03c8655009e2ab463880898356) (ReplayFast.packedGroup 6 0xe6c1b78a791395004e16e801500260bec0a78f5924c9005616e8b251e6e03ac072853924c9002648c8009003e001400a82dd16a20b7437b8b251e6e03ac29c89b4802b002400a801f0046009437b8f2d1fd6186c301938d0e1e240475287471112207428b8027053e00ac01c88a080570b743a3880d0fae145c1c9836f0642418c07f86b30d72166c49a84eb126d009e05288ce8047005400480251202247c153861311960d9493d8113175a1e7c48e865f05560192010c8c9066a231200fc009002e009200ec9c5013e22e200dc8bb12120cd4472401792f6240200ac1ab164a0072009c1d7002307ac89b9264801f1bac3768af6801724d443c4009800600b4004800b000a3cd47f5839f20561a8c353800f0e1e072428b86030026199c9358be6801f07242958569166614d43a68667059e1d7a005cfeb001200b4005800503923cd481f800f0e1e0044011866724d6180c28b802317cd0046007870f1e6a3fac002903f02de072428b8603134a009c333926b0469003e79a8feb000a40fc79281c90c061bdc36e852b0a9222cc007866724d62ccc08886a303de005c0f5801500223d0c26282e6801f1d440d781b113e623a44f786eb0cd20b1444584fe801300b4005800503923fac3018f350dba006c007839f07360a748158207059a02f40578025107a189c0118667003e0024010812b1f11007e333851709ea054418a804301be00d418d801f0b3215dc2da882d105e20243d98e81144a09a457d4023835e00aa007c01b005a002c00281c91fd63cd436e82ff207e008c31385bd005e0e640128253002e068c2f085e70bb60c54187873f028e1ccc2768037001e145c30188cb17ce01cc0ed8c4f042a05ac6e840378ea2082410785531955008e79a801b0a55005637b86dd002a07ac22b401b805a00142a4801b073e0b34057803702a9006e00d8feb000a3cd4313802d0a92002c0e486f70dba05f481f802f0046005c0f385e10bce176c39f93e31666046c32e401b9fd6001401685490016072436e801b2056081c0098667166619740178a2b1f1202bc01bc12b01ce0562017c17d01a6008a00dc9a51fd63cd431385490e1e072428b86dd073e05bc0be903f04a6024c0d180270cce1c8432e811b16f600bc0048bfd0262006c0ef808a80133cd47f586f70dba0b942ab8008805f152461193a525624f12016cfeb00160014301801310ae42b448e4021879e064c0104025800a22ca00ec0050025003e6ea82151911002e79a8feb0c061c54007865100161fdc59980050a2e0092005c00f0ca23fac38a86dd003a1c3c005869d034e3c7c204879c80170e7c3b78005207e07240058017001e194436e8f350e2a3bdc016826b017601ba016c005003a1c3c00787151dee3cd47f5903f02de137c7928651011e145c30186dd0d5a197c017839906de1c842b580932332153401b83c107e246740164037806e1aec35b85b7104a20b474588090e6212e40c54037916e224423e88ac805f215c013d1450ea1002e79a8feb000a40fc00e870f01ee137c0078f250ca21c5404781c90c061bdc36e81d3188e07ac8168011002a006400584ed23c20f544d9942b0cbe1a6c1b7802d004e01140cf8bd30dd62f340cb402781ee009c104820f18c900b607b81c9005a01140ba819e805b03dc0e48751004e154c028401d801e3c9432887151fd600140e48f350dee1b74295801d005e1a74353902b136e03040d2864902162cdc0f784cf0ad221545a7802d063600dc4a9801f006a15dc34640358f5a3222016c569005900be38a800f0ca200741cf402d839224d400988911b5e35040978d96803b3cd429588571e4a00140e486f70dba40fc00e83950e42220426086ad205a005c32f88bb243222e200ec6f7003a07ac099401d802a0b8c070400f8fe6003a00bc0170039008e1cc82070125003e7f580230e1e3cd400787f7000a145c301802580262f9a011c6dd1e6a1c5400385a1001e1bdc2958b33004603049ed89ab004a05f41cf80af22764f3a012c5a1131e024c08f860080471c540078f35000e14ac59986dd0b4200243fb8feb000a17842f382510046081c80f809302fa04ac9e74023892600140e4839f02fa278c49a80130049007e6d6820318f10076207878f1901005e10481f7041e323a009c0670059003e36e8f350e2a001c2d080090dee008c007804d000e1b7479a87150b420024011800f000a1dbc7f582070dee093400980350bbe011c1cd4013805e0e6a007c7150dee1b740078e9d01820692007c6f70b42001438a8f350a56081c2b686dd0f9a048c3b78feb20560bdc2de81c9070a007c17f839b001e4f9c02480f3003a24d4009801680930ec40384023800e168438a8f350dee1b740118049009b0b8c0f380dc8093008c36e8f350e2a001c2d080051fd61bdc1cc824d005e00d433b85df008f010c1fc856b174101160008d371a7a34fc69d86350cdd010e27889e6806b16843008c070c9d00be7f586f70dba003a016c8ab005706c44624027a8523dc462740239e6a14ac0028517199e0e7c9f3915d02de15a40e48935004600960328ddc804721e43a84017991235bc6e580851b2d004e0218067036222aa007c5a10e2a17842f38c050c9e4f8c667930a80130054007801725b6288c29540079fd6189c002c00d003e001400391d31082)) (q (ReplayFast.packedGroup 6 0x140ec40198e3e1aaa007c0011231002e38686c91bf6000400282c316c206a427d80b7003a1252000c00511e2003c44d80011226002438686c70a86208c00540158d0a001a005c0090e1a1bcc00780290bfe001a000c0090002149c389824f0a2e001c0848917120224541b391a68003232c000800980162482000c00f08360054004800d00c6093c07b801b0001005600c88b303560cac00a870d270a237200cc0630836003c164829d1166085c10a81fd0032007c01891cb1915007e680821f18bd006660f877d1a09003e0028019001e06048ea8006801f003c2448006801f003c38686f300420014011801f1ada2d7c672401f972209f400f4023801e1c34363802117221b742a280230b26400c006801e804700845c88005004600344b84023812240f476f82d0801f0014092800f21d500860028382803f00144b8401d9e4a47049de862116c21b2c11f805710c6041a007c00d001d006e42f8914800f001c00d80052576248200dc007002b006c00180051642294a003c01b003a007c3018005123e001c48b8ba70e1e145c00b90ab11e2245448d8015104a20040298f38800f001c8558017800a23c419588b2800f247c00d801f0c06008416a80070046246c48c8529122a166c24f80168047008448d83850c06166c378832b05aa15649218665002a02c400b8f1311162094427849f08f211ec418878921a61a440cb81b3036a075417040078046247c00f802105aa137c301891b0cca001c444888d104e1d242cd80b10f12434c09f801707ba06b40da849f00bd008e79686cb123e007c01086030046246c48c8bbb0782005441287888047245448f801f00420b54301849f1236166c00b4021800a23c200fc005123e007c0108889111e208438686f5122e1b8c36386cb0e26145c6fd88f112360b54011824f1232156486389130a8e208c302803d1195008e48a849f24d1008600f801b0e1a1bd448b87130a2e37ec48f891b000e441448c836f1722093c44d80c71229007e00d801d8006237200dc005003300444b840158cca1bbc74587e3002a441200bc6650dde20d43b8888b0602441200ac301032d004e002832880230014008800d03b22702008c00d065e001400681d91389003e00280b4801700145904009a16221548e58238800f245c48f9243123500160b686f7000e1c3479685291d9e1b7400280090c36002c012800f0022005c32c82bd0f063e0481f85890e4203dc42f840280233b3c00286f71e5a14a4386861b0016128446e88cb1236166c69986eb05ae3e42007c0050dee001c7678f2d0a521c34004861b0016009430186dd0056003c32c82bd0f063e040c1903f0b0616243908127012644b44cf400f803a292400784a51251003e49682d7001e2f1a005c2dd00263cdc00881bd1649002637b80070e1a180c79685290a2e001431380250016002479b80df00322c9427281ab122a3a0440387ff1d2a2472004c007004a002c37b8f2d0a52145c3868ecf0dba001400a80090ae6006c7c08f73048240ac03b83cf124a1c9200dc4a10c6e12ec4008811003e06c400d401f94d2090c4bb4009800e3b3c012800b002a1bdc7968517003e00842728009210e032c48e4021908e008a00fc007004a002c00a86f71e5a14a438686dd003e3e047b98241205601dc01d8667079e06c48f48724803f1bdc79685170fe2008a00ac0070dee3cb4294870d1d9e1b74015801f1f023dcc120902b00ee00ec33381b11491002e37b8f2d000a14a4767800b05ba0052005c6f70e1a180c79685290a2e0014013800b004215cc0d7802b24aa008493d82a1035e20fc3a390631d322144489891d0b3208ec04386908057238419a8904804f1bdc79685290a2e3b3c42b801f00471e8c404885f1d01007e44f837b125100760d893fe80331bdc79680030a5200fa00ac01516a1002e7c0921d1ee5002652583351549001e00280090016006479b8b25037a000c0e281ab05ba1bdc36e883d02f2001c7f5861b0c0601fc07280fb123624744808669215a0e1c0ba400780120064005883d0dee001c38686dd164a06f40e282dd03d23cdc0bc84df04fa000c17f803f038e029c21983a107da1d0412b866d123e16f41f187e71f063dd433585e1047a1d8200dc93b0512229a00cc00b000a3fac30188b311ba06c41ae8eef215a0bd448a8193123a1fdc46c400b8012001400582dd1e6e010400c801b05ba1bdc7f5870f0c36004200dc00b271a000c0c4800904fa1b7416e804b008212ac37b8f3701d203ec59281ab0032001400d8a19027614d412b870d07ca19b430183492159006e37b862714e60042005c0090016006c00f80168037001400f801b115a001438786f70e1a186c00e8f2d0a2e22e445888bd0172166c16b8b6e803f1bdc386861b1e5a145c48c870f0f0605bc878836f003e154c5e286eb0dda299a00ec6eb0dda276a005c0090016001400d80170dee443c002870f003a26f41b189c48017002c4a1800b1e6a145c475801f86ba007a005c919000a3fac3018f350a2e1c3c0058023003e0d743f88a4b0a921bb42ac84f724de23a200fc70f003e245a011c1b10412009c011865b244e19142bd40238ad2154c3f88b330066008a013c01f1495002e4e6870f137a0d74005402380b61d7a00fc5590dda46845ec907e80173ce40058e8b02de) (ReplayFast.packedGroup 2 0xa891f0002247400289010006237400480170c42002a002c013070a0042000c001000a000c00b88dc800b000400d88b28003003446e8009000a001c0098f2523824ef447886211202246c36586f505aa003c00081090586167433489170a56232c00c84ff06d206cc8f9888a8037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45544 : (runProg 6 (evenMask 217) (s45544,get4 s45544 0) p45544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h93 h94 h100 h109 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u67 := (R (R (R (R Z4002 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u69 := (R (R (R (R Z4004 u12 12) u36 36) u76 76) u100 100)
  have u29 := (R (R (R (R (R Z4814 u12 12) u36 36) u76 76) u93 93) u100 100)
  have u45 := (R (R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100) u109 109)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s45544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z5235 u36 36) u100 100),Z977,Z977⟩,⟨(R u45 Z1885 45),Z6500,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2665,Z7609,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),Z5439,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,Z6793,Z2054,Z2054⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨Z506,(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),Z506,Z506⟩,⟨(R u28 Z1346 28),Z5781,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,Z6957,Z2230,Z2230⟩,Z3071⟩,⟨⟨Z800,(R (R Z4979 u36 36) u100 100),Z800,Z800⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6162,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2485,Z7261,Z2485,Z2485⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z5264,Z1000,Z1000⟩,⟨Z1931,Z6628,Z1931,Z1931⟩,⟨Z2710,Z7668,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4742 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,(R (R Z5587 u36 36) u100 100),Z1195,Z1195⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6818,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z2916⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,⟨(R Z1390 u92 92),Z5866,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7054,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z851 65),Z5048,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7327,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1032 29),(R (R Z5315 u36 36) u100 100),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1973,Z6700,Z1973,Z1973⟩,⟨Z2758,Z7728,Z2758,Z2758⟩⟩,⟨⟨Z387,(R (R Z4765 u12 12) u76 76),Z387,Z387⟩,⟨Z1225,(R (R Z5654 u36 36) u100 100),Z1225,Z1225⟩,⟨Z2163,Z6878,Z2163,Z2163⟩,(R u121 Z2950 121)⟩,⟨⟨(R Z678 u46 46),(R (R Z4885 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6016,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 Z2386 126),Z7092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3325⟩,⟨⟨Z902,(R (R Z5090 u36 36) u100 100),Z902,Z902⟩,⟨Z1712,Z6324,Z1712,Z1712⟩,⟨Z2619,Z7483,Z2619,Z2619⟩,Z3564⟩⟩,⟨⟨⟨Z247,Z3839,Z247,Z247⟩,⟨Z1081,Z5379,Z1081,Z1081⟩,⟨(R u71 Z2010 71),Z6732,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,Z7808,Z2826,Z2826⟩⟩,⟨⟨Z459,(R (R Z4789 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5691 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6896,Z2194,Z2194⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6084,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z7163,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3378⟩,⟨⟨Z945,Z5183,Z945,Z945⟩,⟨(R (R Z1788 u3 3) u36 36),Z6416,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2646,Z7565,Z2646,Z2646⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z5243,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1900,Z6524,Z1900,Z1900⟩,⟨(R u50 Z2670 50),Z7618,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u7 Z314 7),Z3882,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,Z6803,Z2064,Z2064⟩,Z2885⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4831 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1352,Z5798,Z1352,Z1352⟩,⟨Z2235,Z6978,Z2235,Z2235⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4999 u36 36) u100 100),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1608,Z6180,Z1608,Z1608⟩,⟨Z2493,Z7287,Z2493,Z2493⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,Z5275,Z1008,Z1008⟩,⟨(R (R Z1950 u46 46) u54 54),Z6648,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7683,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4749 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R (R Z5593 u36 36) u100 100),Z1203,Z1203⟩,⟨(R u121 Z2112 121),Z6835,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2925 u128 128)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z4859 u12 12) u76 76),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u28 Z1395 28),Z5964,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2280,Z7061,Z2280,Z2280⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z859,Z5060,Z859,Z859⟩,⟨(R u1 Z1674 1),Z6264,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z7396,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3823,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1046 u5 5),(R (R Z5353 u36 36) u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨Z2767,Z7732,Z2767,Z2767⟩⟩,⟨⟨Z410,(R (R Z4771 u12 12) u76 76),Z410,Z410⟩,⟨(R Z1229 u87 87),(R (R Z5661 u36 36) u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2169,Z6883,Z2169,Z2169⟩,(R u121 Z2955 121)⟩,⟨⟨Z689,(R (R Z4895 u12 12) u76 76),Z689,Z689⟩,⟨(R u29 Z1455 29),Z6030,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u126 Z2393 126),Z7116,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3335⟩,⟨⟨(R Z912 u114 114),(R (R Z5128 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1734 u36 36),Z6348,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,Z7496,Z2629,Z2629⟩,Z3581⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3859,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1098 u54 54),Z5387,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2018 71),Z6745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2836 63),Z7827,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z476,(R (R Z4795 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1290 28),(R (R Z5702 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1518 62),Z6104,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7179,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3385⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5195,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1802,Z6440,Z1802,Z1802⟩,⟨Z2651,Z7576,Z2651,Z2651⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z985 28),(R (R Z5248 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6576,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u50 Z2677 50),Z7625,(R u50 Z2677 50),(R u50 Z2677 50)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4733 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5455,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6810,Z2076,Z2076⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4836 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1379,Z5811,Z1379,Z1379⟩,⟨Z2239,Z7008,Z2239,Z2239⟩,(R Z3121 u92 92)⟩,⟨⟨(R u1 Z814 1),Z5008,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1623 28),Z6200,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2503 u128 128),Z7293,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),Z5295,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1955,Z6668,Z1955,Z1955⟩,⟨Z2731,Z7705,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4755 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1207,Z5615,Z1207,Z1207⟩,⟨(R u121 Z2125 121),Z6857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2930 u128 128)⟩,⟨⟨Z654,(R (R Z4865 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 Z1401 28),Z5980,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7069,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u50 Z879 50),Z5066,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u65 Z1694 65),Z6284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u50 Z2576 50),Z7421,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3531⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z3827,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5360 u36 36) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),Z6718,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),Z7778,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4779 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u87 87),(R (R Z5669 u36 36) u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z699 u94 94),(R (R Z4901 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u29 Z1464 29),Z6044,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u45 Z2402 45),Z7147,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3352⟩,⟨⟨(R Z916 u114 114),(R (R Z5134 u36 36) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1760 u100 100),Z6368,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2633,Z7515,Z2633,Z2633⟩,Z3589⟩⟩,⟨⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1105,Z5401,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z7843,Z2852,Z2852⟩⟩,⟨⟨Z486,(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),Z486,Z486⟩,⟨Z1305,Z5744,Z1305,Z1305⟩,⟨Z2219,Z6914,Z2219,Z2219⟩,(R u57 Z3034 57)⟩,⟨⟨Z768,Z4945,Z768,Z768⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6124,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2454,Z7215,Z2454,Z2454⟩,Z3410⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5201,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6460,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2657,Z7584,Z2657,Z2657⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5254 u36 36) u100 100),Z989,Z989⟩,⟨(R (R Z1923 u69 69) u109 109),Z6592,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R Z2691 u36 36),Z7631,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4738 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5500,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u100 100),Z6814,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2908⟩,⟨⟨Z599,(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),Z599,Z599⟩,⟨Z1386,Z5847,Z1386,Z1386⟩,⟨Z2243,Z7034,Z2243,Z2243⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z843 65),Z5017,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6224,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z7320,Z2507,Z2507⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),Z5305,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1963,Z6688,Z1963,Z1963⟩,⟨(R (R Z2741 u54 54) u61 61),Z7718,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4759 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1221,Z5647,Z1221,Z1221⟩,⟨(R (R Z2157 u46 46) u58 58),Z6867,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2945 57)⟩,⟨⟨Z664,(R (R Z4872 u12 12) u76 76),Z664,Z664⟩,⟨(R u28 Z1409 28),Z6000,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u45 Z2313 45),Z7084,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3320⟩,⟨⟨Z891,Z5071,Z891,Z891⟩,⟨(R u65 Z1701 65),Z6300,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7458,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3831,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1076,Z5370,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z7791,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4784 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5678 u36 36) u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2186,Z6892,Z2186,Z2186⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z704 u94 94),Z4914,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u29 Z1472 29) u61 61),Z6060,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R u63 Z2407 63),Z7151,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3359⟩,⟨⟨(R Z940 u3 3),Z5150,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6392,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2642,Z7538,Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3874,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1115,Z5413,Z1115,Z1115⟩,⟨Z2044,Z6779,Z2044,Z2044⟩,⟨(R Z2872 u127 127),Z7849,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4808 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5759,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,Z6932,Z2224,Z2224⟩,(R u121 Z3058 121)⟩,⟨⟨Z782,Z4950,Z782,Z782⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6148,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2472,Z7226,Z2472,Z2472⟩,Z3424⟩,⟨⟨Z973,Z5209,Z973,Z973⟩,⟨(R Z1817 u67 67),Z6476,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2661,Z7601,Z2661,Z2661⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z5236,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u45 Z1888 45),Z6508,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2666,Z7613,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),Z5440,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2055 u36 36),Z6794,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4827 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u28 Z1347 28),Z5784,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z6968,Z2232,Z2232⟩,(R u28 Z3080 28)⟩,⟨⟨Z804,Z4987,Z804,Z804⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z6168,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2487,Z7262,Z2487,Z2487⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,Z5266,Z1002,Z1002⟩,⟨Z1937,Z6632,Z1937,Z1937⟩,⟨(R (R Z2713 u100 100) u114 114),Z7679,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4746 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,(R (R Z5588 u36 36) u100 100),Z1197,Z1197⟩,⟨(R u57 Z2093 57),Z6825,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2917⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4855 u12 12) u76 76),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1391 u92 92),Z5869,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,Z7055,Z2269,Z2269⟩,(R u63 Z3229 63)⟩,⟨⟨(R u65 Z853 65),Z5052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z6248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7331,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1034 29),Z5323,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨Z1974,Z6704,Z1974,Z1974⟩,⟨Z2761,Z7729,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4766 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1226,(R (R Z5656 u36 36) u100 100),Z1226,Z1226⟩,⟨Z2164,Z6879,Z2164,Z2164⟩,(R u121 Z2951 121)⟩,⟨⟨Z679,(R (R Z4886 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6020,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 Z2388 126),Z7103,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3326⟩,⟨⟨Z904,Z5098,Z904,Z904⟩,⟨(R u50 Z1720 50),Z6328,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2620,Z7484,Z2620,Z2620⟩,Z3566⟩⟩,⟨⟨⟨Z267,Z3841,Z267,Z267⟩,⟨Z1082,Z5380,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6733,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2827 63),Z7812,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4790 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5698 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,Z3018⟩,⟨⟨(R u7 Z716 7),(R (R Z4925 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1513 62),Z6092,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z7164,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,Z3380⟩,⟨⟨Z947,Z5184,Z947,Z947⟩,⟨(R (R Z1789 u3 3) u36 36),Z6424,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2647,Z7567,Z2647,Z2647⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5244,Z982,Z982⟩,⟨Z1903,Z6528,Z1903,Z1903⟩,⟨Z2671,Z7620,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z6804,Z2070,Z2070⟩,Z2888⟩,⟨⟨(R Z519 u3 3),(R (R Z4833 u12 12) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨Z2236,Z6987,Z2236,Z2236⟩,Z3105⟩,⟨⟨(R Z808 u79 79),(R (R Z5000 u36 36) u100 100),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u28 Z1611 28),Z6184,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2495,Z7288,Z2495,Z2495⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z5278,Z1009,Z1009⟩,⟨Z1951,Z6652,Z1951,Z1951⟩,⟨(R Z2717 u100 100),Z7687,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4751 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1204,(R (R Z5596 u36 36) u100 100),Z1204,Z1204⟩,⟨(R u121 Z2117 121),Z6836,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2926 u128 128)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z4861 u12 12) u76 76),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1396 28),Z5968,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7064,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z864,(R (R Z5061 u36 36) u100 100),Z864,Z864⟩,⟨(R u1 Z1675 1),Z6268,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2556 u114 114),Z7397,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z3824,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1056,(R (R Z5354 u36 36) u100 100),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z6715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2769,Z7771,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u87 87),(R (R Z5665 u36 36) u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,(R u121 Z2956 121)⟩,⟨⟨Z691,(R (R Z4896 u12 12) u76 76),Z691,Z691⟩,⟨(R u29 Z1458 29),Z6032,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u126 Z2394 126),Z7120,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3337⟩,⟨⟨(R Z913 u114 114),(R (R Z5129 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1743,Z6352,Z1743,Z1743⟩,⟨Z2630,Z7498,Z2630,Z2630⟩,Z3583⟩⟩,⟨⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R Z1101 u54 54),Z5388,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2019 71),Z6746,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2839 63),Z7828,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z483,(R (R Z4796 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1299 28),(R (R Z5703 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2212,Z6903,Z2212,Z2212⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z723 7),(R (R Z4940 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1519 62),Z6108,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7203,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3386⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5196 u36 36) u100 100),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1803,Z6444,Z1803,Z1803⟩,⟨Z2652,Z7577,Z2652,Z2652⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R Z5249 u36 36) u100 100),Z986,Z986⟩,⟨(R Z1920 u69 69),Z6580,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u50 Z2679 50),Z7627,(R u50 Z2679 50),(R u50 Z2679 50)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R Z4734 u12 12) u76 76),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z1143 7),Z5459,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z6811,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1381,Z5812,Z1381,Z1381⟩,⟨Z2240,Z7021,Z2240,Z2240⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u1 Z817 1),Z5012,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1630 u64 64),Z6208,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2504 u128 128),Z7294,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1018 u92 92),Z5296,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,⟨Z2735,Z7707,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1208,Z5643,Z1208,Z1208⟩,⟨(R Z2131 u109 109),Z6858,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2939 57)⟩,⟨⟨Z655,(R (R Z4866 u12 12) u76 76),Z655,Z655⟩,⟨(R u28 Z1403 28),Z5984,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7073,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3317⟩,⟨⟨(R u50 Z882 50),Z5068,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u65 Z1695 65),Z6288,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7440,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨Z179,Z3828,Z179,Z179⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R Z5361 u36 36) u100 100),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1990 7),Z6719,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z7787,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4780 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5670 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2180,Z6888,Z2180,Z2180⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z701 u94 94),Z4904,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u29 Z1469 29) u61 61),Z6048,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z7148,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3353⟩,⟨⟨Z917,(R (R Z5135 u36 36) u100 100),Z917,Z917⟩,⟨(R (R Z1761 u100 100) u114 114),Z6376,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2634,Z7518,Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1106,Z5408,Z1106,Z1106⟩,⟨Z2024,Z6764,Z2024,Z2024⟩,⟨Z2854,Z7844,Z2854,Z2854⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4802 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1313 u58 58),Z5745,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2220,Z6918,Z2220,Z2220⟩,(R u121 Z3046 121)⟩,⟨⟨Z774,Z4947,Z774,Z774⟩,⟨(R u63 Z1560 63),Z6128,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z7221,Z2459,Z2459⟩,Z3413⟩,⟨⟨Z970,Z5203,Z970,Z970⟩,⟨(R (R Z1814 u67 67) u100 100),Z6464,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2658,Z7586,Z2658,Z2658⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3756,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z990 28),(R (R Z5255 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,⟨Z2697,Z7632,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5503,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u100 100),Z6815,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2910⟩,⟨⟨(R u45 Z606 45),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1387,Z5850,Z1387,Z1387⟩,⟨Z2245,Z7036,Z2245,Z2245⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z845 65),Z5022,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6232,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7323,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5307,Z1023,Z1023⟩,⟨Z1969,Z6690,Z1969,Z1969⟩,⟨(R (R Z2744 u54 54) u61 61),Z7723,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4761 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5648,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z6869,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨Z666,(R (R Z4873 u12 12) u76 76),Z666,Z666⟩,⟨(R u28 Z1412 28),Z6004,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z7087,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3321⟩,⟨⟨Z892,Z5075,Z892,Z892⟩,⟨(R u65 Z1703 65),Z6304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7459,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z3833,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z7793,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4786 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5688 u36 36) u100 100),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2187,Z6893,Z2187,Z2187⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z707 7),Z4917,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6068,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2408,Z7154,Z2408,Z2408⟩,Z3372⟩,⟨⟨(R Z941 u3 3),Z5160,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1765,Z6400,Z1765,Z1765⟩,⟨Z2643,Z7541,Z2643,Z2643⟩,Z3632⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,Z5415,Z1118,Z1118⟩,⟨Z2050,Z6780,Z2050,Z2050⟩,⟨(R (R Z2873 u87 87) u127 127),Z7850,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4809 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1339 u94 94),Z5770,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,Z6933,Z2225,Z2225⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z783 u12 12),Z4953,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z6152,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7227,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3425⟩,⟨⟨Z974,(R (R Z5210 u36 36) u100 100),Z974,Z974⟩,⟨Z1871,Z6484,Z1871,Z1871⟩,⟨Z2662,Z7602,Z2662,Z2662⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),Z5237,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1894 u5 5),Z6512,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u50 Z2667 50),Z7615,(R u50 Z2667 50),(R u50 Z2667 50)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),Z5441,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z6795,Z2058,Z2058⟩,Z2878⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4828 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1349 28),Z5786,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z6969,Z2233,Z2233⟩,(R u28 Z3081 28)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4992 u36 36) u100 100),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1606,Z6172,Z1606,Z1606⟩,⟨Z2489,Z7264,Z2489,Z2489⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z5270,Z1003,Z1003⟩,⟨(R (R Z1948 u46 46) u54 54),Z6636,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2714 u114 114),Z7681,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4747 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,(R (R Z5589 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6827,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z2920⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z4856 u12 12) u76 76),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1392 u92 92),Z5956,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2271,Z7059,Z2271,Z2271⟩,(R u63 Z3230 63)⟩,⟨⟨(R u65 Z854 65),Z5057,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6252,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7392,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R u29 Z1038 29),(R (R Z5340 u36 36) u100 100),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1975,Z6708,Z1975,Z1975⟩,⟨Z2764,Z7730,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4768 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,(R (R Z5658 u36 36) u100 100),Z1227,Z1227⟩,⟨Z2166,Z6881,Z2166,Z2166⟩,(R u121 Z2953 121)⟩,⟨⟨Z680,(R (R Z4887 u12 12) u76 76),Z680,Z680⟩,⟨(R u29 Z1449 29),Z6024,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R u126 Z2390 126),Z7105,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3328⟩,⟨⟨Z907,(R (R Z5115 u36 36) u100 100),Z907,Z907⟩,⟨(R u50 Z1729 50),Z6332,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2623,Z7486,Z2623,Z2623⟩,Z3568⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3854,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1087,Z5383,Z1087,Z1087⟩,⟨(R u71 Z2013 71),Z6737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2830 63),Z7813,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z472,(R (R Z4792 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z5699 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6898,Z2200,Z2200⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1515 62),Z6096,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2432,Z7167,Z2432,Z2432⟩,Z3382⟩,⟨⟨Z952,Z5187,Z952,Z952⟩,⟨(R (R Z1790 u3 3) u36 36),Z6428,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2648,Z7569,Z2648,Z2648⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3718,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z983,Z5245,Z983,Z983⟩,⟨Z1909,Z6532,Z1909,Z1909⟩,⟨Z2673,Z7621,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6806,Z2071,Z2071⟩,Z2897⟩,⟨⟨Z535,(R (R Z4834 u12 12) u76 76),Z535,Z535⟩,⟨Z1359,Z5800,Z1359,Z1359⟩,⟨Z2237,Z6988,Z2237,Z2237⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5005,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u28 Z1612 28),Z6188,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2498,Z7291,Z2498,Z2498⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1012,Z5281,Z1012,Z1012⟩,⟨Z1953,Z6656,Z1953,Z1953⟩,⟨(R (R Z2718 u100 100) u114 114),Z7701,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4752 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z5601,Z1205,Z1205⟩,⟨(R u121 Z2119 121),Z6837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2928 u128 128)⟩,⟨⟨Z652,(R (R Z4863 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1398 28),Z5972,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2291 u76 76),Z7065,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u50 Z873 50),Z5063,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u65 Z1689 65),Z6272,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u50 Z2563 50),Z7398,(R u50 Z2563 50),(R u50 Z2563 50)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3825,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5356 u36 36) u100 100),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1984 7),Z6716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2770,Z7772,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4774 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u87 87),(R (R Z5667 u36 36) u100 100),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2173,Z6885,Z2173,Z2173⟩,(R u121 Z2957 121)⟩,⟨⟨Z693,(R (R Z4898 u12 12) u76 76),Z693,Z693⟩,⟨(R u29 Z1459 29),Z6036,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2396 u109 109),Z7124,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3341⟩,⟨⟨(R Z914 u114 114),(R (R Z5131 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨Z2631,Z7499,Z2631,Z2631⟩,Z3585⟩⟩,⟨⟨⟨Z288,Z3861,Z288,Z288⟩,⟨(R Z1102 u54 54),Z5398,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2842 63),Z7832,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z484,(R (R Z4797 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1300 28),(R (R Z5705 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2216,Z6905,Z2216,Z2216⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1520 62),Z6112,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7204,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3388⟩,⟨⟨(R Z967 u67 67),Z5198,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1805,Z6448,Z1805,Z1805⟩,⟨Z2655,Z7580,Z2655,Z2655⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),(R (R Z5251 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6584,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u50 Z2681 50),Z7628,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨Z334,(R (R Z4735 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5460,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6812,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2905⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1384,Z5844,Z1384,Z1384⟩,⟨Z2241,Z7031,Z2241,Z2241⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z6212,Z1640,Z1640⟩,⟨(R Z2505 u128 128),Z7298,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),Z5303,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,⟨Z2738,Z7712,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4757 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1219,Z5644,Z1219,Z1219⟩,⟨Z2145,Z6864,Z2145,Z2145⟩,(R u57 Z2940 57)⟩,⟨⟨Z657,(R (R Z4869 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1405 28),Z5988,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u45 Z2306 45),Z7078,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩,⟨⟨(R u50 Z884 50),Z5069,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u65 Z1698 65),Z6292,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7456,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3829,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5366,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u7 Z1992 7),Z6720,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z7788,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4781 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5673 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z6889,Z2183,Z2183⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z702 u94 94),Z4905,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u29 Z1470 29) u61 61),Z6052,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u45 Z2405 45),Z7149,(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3355⟩,⟨⟨Z935,(R (R Z5136 u36 36) u100 100),Z935,Z935⟩,⟨(R (R Z1762 u100 100) u114 114),Z6380,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2635,Z7519,Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨Z2030,Z6775,Z2030,Z2030⟩,⟨Z2857,Z7845,Z2857,Z2857⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4803 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z5750,Z1322,Z1322⟩,⟨Z2222,Z6919,Z2222,Z2222⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z779 u12 12),Z4948,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u63 Z1563 63),Z6136,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2461,Z7223,Z2461,Z2461⟩,Z3415⟩,⟨⟨Z971,Z5204,Z971,Z971⟩,⟨(R (R Z1815 u67 67) u100 100),Z6468,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2659,Z7587,Z2659,Z2659⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z997,(R (R Z5256 u36 36) u100 100),Z997,Z997⟩,⟨Z1925,Z6600,Z1925,Z1925⟩,⟨Z2699,Z7639,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4740 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5504,Z1182,Z1182⟩,⟨Z2083,Z6816,Z2083,Z2083⟩,Z2911⟩,⟨⟨(R u45 (R u29 Z609 29) 45),(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100),(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,⟨(R Z1388 u92 92),Z5863,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,Z7037,Z2248,Z2248⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z847 65),Z5027,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6236,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7324,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1025 29),Z5308,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1971,Z6694,Z1971,Z1971⟩,⟨Z2748,Z7724,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4763 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5650,Z1223,Z1223⟩,⟨(R (R Z2161 u46 46) u58 58),Z6872,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z675 u46 46),(R (R Z4874 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6008,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z7088,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3322⟩,⟨⟨Z895,(R (R Z5076 u36 36) u100 100),Z895,Z895⟩,⟨(R u65 Z1704 65),Z6308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7460,Z2613,Z2613⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z3835,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨Z1078,Z5375,Z1078,Z1078⟩,⟨(R u7 Z1997 7),Z6727,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2821 u114 114),Z7794,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z436,(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),Z436,Z436⟩,⟨(R u121 Z1265 121),(R (R Z5689 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6894,Z2188,Z2188⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z710 7),Z4918,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6076,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u63 Z2411 63),Z7155,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3373⟩,⟨⟨(R Z942 u3 3),Z5174,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1779,Z6404,Z1779,Z1779⟩,⟨Z2644,Z7558,Z2644,Z2644⟩,Z3639⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1121,(R (R Z5431 u36 36) u100 100),Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z6790,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2874 u87 87),Z7851,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4810 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5772,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2226,Z6937,Z2226,Z2226⟩,(R u121 Z3060 121)⟩,⟨⟨Z798,Z4955,Z798,Z798⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6154,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7229,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3427⟩,⟨⟨(R u28 Z975 28),Z5218,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u45 Z1876 45),Z6488,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨Z2663,Z7604,Z2663,Z2663⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨Z1898,Z6516,Z1898,Z1898⟩,⟨(R u50 Z2668 50),Z7616,(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R (R Z5443 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,Z6801,Z2059,Z2059⟩,Z2884⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4829 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 Z1350 28),Z5797,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2234,Z6970,Z2234,Z2234⟩,(R u28 Z3091 28)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4998 u36 36) u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u28 Z1607 28),Z6176,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2491,Z7284,Z2491,Z2491⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,Z5272,Z1006,Z1006⟩,⟨(R (R Z1949 u46 46) u54 54),Z6644,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7682,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4748 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1200,(R (R Z5591 u36 36) u100 100),Z1200,Z1200⟩,⟨(R u57 Z2099 57),Z6828,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2923⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z4857 u12 12) u76 76),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1393,Z5960,Z1393,Z1393⟩,⟨Z2274,Z7060,Z2274,Z2274⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z856 65),Z5058,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7393,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨(R u29 Z1041 29),(R (R Z5352 u36 36) u100 100),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1976,Z6712,Z1976,Z1976⟩,⟨Z2766,Z7731,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4769 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R (R Z5659 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2167,Z6882,Z2167,Z2167⟩,(R u121 Z2954 121)⟩,⟨⟨Z683,(R (R Z4894 u12 12) u76 76),Z683,Z683⟩,⟨(R u29 Z1450 29),Z6028,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u126 Z2391 126),Z7114,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3331⟩,⟨⟨Z911,(R (R Z5127 u36 36) u100 100),Z911,Z911⟩,⟨(R u50 Z1732 50),Z6340,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2626,Z7490,Z2626,Z2626⟩,Z3570⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3858,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1088,Z5385,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6744,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2834 63),Z7817,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z473,(R (R Z4794 u12 12) u76 76),Z473,Z473⟩,⟨Z1288,(R (R Z5700 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2206,Z6899,Z2206,Z2206⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z720 7),Z4933,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1516 62),Z6100,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7168,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3384⟩,⟨⟨Z958,Z5193,Z958,Z958⟩,⟨(R Z1791 u3 3),Z6432,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2649,Z7575,Z2649,Z2649⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z984 28),(R (R Z5247 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1918 u109 109),Z6572,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2675,Z7624,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3885,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z6807,Z2072,Z2072⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4835 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1378,Z5809,Z1378,Z1378⟩,⟨Z2238,Z6991,Z2238,Z2238⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z811,Z5007,Z811,Z811⟩,⟨Z1614,Z6192,Z1614,Z1614⟩,⟨(R Z2501 u128 128),Z7292,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1015,Z5283,Z1015,Z1015⟩,⟨Z1954,Z6664,Z1954,Z1954⟩,⟨Z2719,Z7704,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4753 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,Z5612,Z1206,Z1206⟩,⟨(R u121 Z2123 121),Z6852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2929 u128 128)⟩,⟨⟨Z653,(R (R Z4864 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1399 28),Z5976,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7068,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u50 Z877 50),Z5064,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u65 Z1692 65),Z6276,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u50 Z2570 50),Z7408,(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3525⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),Z3826,(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1071 u87 87) u93 93),(R (R Z5358 u36 36) u100 100),(R (R Z1071 u87 87) u93 93),(R (R Z1071 u87 87) u93 93)⟩,⟨(R u7 Z1986 7),Z6717,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2771,Z7775,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4775 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u87 87),(R (R Z5668 u36 36) u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2175,Z6886,Z2175,Z2175⟩,(R u121 Z2958 121)⟩,⟨⟨Z696,(R (R Z4899 u12 12) u76 76),Z696,Z696⟩,⟨(R u29 Z1461 29),Z6040,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2401,Z7126,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R Z915 u114 114),(R (R Z5133 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6360,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z7508,Z2632,Z2632⟩,Z3586⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1103,Z5400,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7837,Z2848,Z2848⟩⟩,⟨⟨Z485,(R (R Z4800 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1302 28),Z5736,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,Z6906,Z2217,Z2217⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z758,Z4942,Z758,Z758⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7212,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3390⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5199,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1808,Z6452,Z1808,Z1808⟩,⟨Z2656,Z7582,Z2656,Z2656⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z988 28),(R (R Z5253 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6588,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2684,Z7630,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4736 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5499,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z6813,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2907⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1385,Z5845,Z1385,Z1385⟩,⟨Z2242,Z7032,Z2242,Z2242⟩,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6216,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2506 u128 128),Z7317,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),Z5304,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1962,Z6684,Z1962,Z1962⟩,⟨(R (R Z2740 u54 54) u61 61),Z7713,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4758 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1220,Z5645,Z1220,Z1220⟩,⟨Z2151,Z6866,Z2151,Z2151⟩,(R u57 Z2941 57)⟩,⟨⟨Z663,(R (R Z4871 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1407 28),Z5996,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u45 Z2310 45),Z7083,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3319⟩,⟨⟨Z885,Z5070,Z885,Z885⟩,⟨(R u65 Z1700 65),Z6296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7457,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3830,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5368,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1993 7),Z6723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),Z7790,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4782 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5676 u36 36) u100 100),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2185,Z6890,Z2185,Z2185⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z703 u94 94),Z4910,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u29 Z1471 29) u61 61),Z6056,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2406,Z7150,Z2406,Z2406⟩,Z3357⟩,⟨⟨(R Z938 u3 3),Z5141,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1763 u114 114),Z6384,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2640,Z7520,Z2640,Z2640⟩,Z3615⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z1114,Z5410,Z1114,Z1114⟩,⟨Z2038,Z6776,Z2038,Z2038⟩,⟨Z2863,Z7848,Z2863,Z2863⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4806 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5756,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,Z6923,Z2223,Z2223⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z780 u12 12),Z4949,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6144,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2463,Z7225,Z2463,Z2463⟩,Z3422⟩,⟨⟨(R u28 Z972 28),Z5206,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6472,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2660,Z7599,Z2660,Z2660⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5261,Z999,Z999⟩,⟨Z1928,Z6620,Z1928,Z1928⟩,⟨Z2701,Z7659,Z2701,Z2701⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4741 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z5506,Z1193,Z1193⟩,⟨(R u57 Z2086 57),Z6817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2914⟩,⟨⟨(R u45 (R u29 Z615 29) 45),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,⟨(R Z1389 u92 92),Z5864,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z7050,Z2254,Z2254⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z849 65),Z5047,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6240,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z7326,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5310,Z1027,Z1027⟩,⟨Z1972,Z6696,Z1972,Z1972⟩,⟨Z2757,Z7727,Z2757,Z2757⟩⟩,⟨⟨Z386,(R (R Z4764 u12 12) u76 76),Z386,Z386⟩,⟨Z1224,(R (R Z5653 u36 36) u100 100),Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),Z6875,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z677 u46 46),(R (R Z4884 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1416 28),Z6012,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7090,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3324⟩,⟨⟨Z901,Z5081,Z901,Z901⟩,⟨Z1706,Z6316,Z1706,Z1706⟩,⟨Z2616,Z7480,Z2616,Z2616⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3837,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6729,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z7796,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4788 u12 12) u76 76),Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z5690 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z713 7),Z4921,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6080,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z7158,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3375⟩,⟨⟨(R Z943 u3 3),Z5175,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6408,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2645,Z7559,Z2645,Z2645⟩,Z3642⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3877,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z5432,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),Z6791,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7852,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4811 u12 12) u76 76),Z493,Z493⟩,⟨Z1341,Z5779,Z1341,Z1341⟩,⟨Z2228,Z6955,Z2228,Z2228⟩,(R Z3069 u127 127)⟩,⟨⟨Z799,Z4962,Z799,Z799⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z6156,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7259,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3428⟩,⟨⟨Z976,Z5219,Z976,Z976⟩,⟨(R u45 Z1879 45),Z6492,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2664,Z7607,Z2664,Z2664⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45544 ok45544)
