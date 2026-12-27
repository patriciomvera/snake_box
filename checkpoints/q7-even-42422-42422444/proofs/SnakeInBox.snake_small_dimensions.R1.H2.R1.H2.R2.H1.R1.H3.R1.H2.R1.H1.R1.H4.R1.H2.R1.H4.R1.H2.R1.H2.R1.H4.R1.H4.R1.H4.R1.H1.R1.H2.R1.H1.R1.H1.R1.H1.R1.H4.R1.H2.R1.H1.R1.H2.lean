import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30653 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92368037117992) (lf 909835983762571334) (lf 155653)) (node (lf 129205167022243) (lf 1008898682219397160) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301387) (lf 128649974808648) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506990739632) (lf 7453376395475658784780) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1302673) (lf 112155286896647) (lf 1302673) (lf 1302673)) (node (lf 106114751766697) (lf 918836590779400250) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 8634112172065223917654) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 936831193247776790) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 100067101212700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 864793387868880954) (lf 4362575901) (lf 4362575901)) (node (lf 120410684874907) (lf 1044917586049024008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 1044943975939096608) (lf 3440941) (lf 3440941))) (node (node (lf 10773096719422698307588) (lf 128649974808604) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7674755336560062316552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 7453340383171314171946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 963864887317676076) (lf 1044957172897398858) (lf 4630585349)) (node (lf 11068316686594672508940) (lf 1008906383632629804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465227) (lf 9150548943038434689100) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 6272586621870053474326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 136348770959432) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1080969475899916352) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1080990361923141732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 6494019610548032061466) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 117659958689820) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 1035930175722291258) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 7674566185375712411656) (lf 15101321435) (lf 15101321435)) (node (lf 3162431) (lf 7453232293481722200100) (lf 3162431) (lf 3162431))) (node (node (lf 127005875298467) (lf 100066833104936) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575865442438) (lf 9150566950839874437184) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803303) (lf 7453160222693544607756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 972870985383084074) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300038) (lf 117659959091286) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 864785693166534700) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1080981565829988436) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 1044926383081701398) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1008923973604081750) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161190) (lf 1117004869988712524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061472918) (lf 936836691275677728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162395) (lf 7969930273233320935450) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 918839882200645660) (lf 14966841503) (lf 14966841503)) (node (lf 12953567408) (lf 1116994970223018042) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315920) (lf 7674593206973476683784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408201) (lf 8191264186018032074788) (lf 3408201) (lf 3408201))) (node (node (lf 2751766537) (lf 7896071247040891846696) (lf 2751766537) (lf 2751766537)) (node (lf 50033081294923) (lf 112156897542216) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900137643) (lf 7674566187574735667212) (lf 130307900137643) (lf 130307900137643)) (node (lf 3449251) (lf 1044946176036126768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 80999653353768227677749252) (lf 136351656796280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 94564711563308) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 1053968763756265556) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708339416) (lf 7305793441184017317910) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10805764233) (lf 128652189450340) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 1035947773277290586) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 6124949611188743929864) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 128649974579228) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1116994970223149114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1044931879700398088) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829))) (node (node (lf 1044931881915941000) (lf 918826689671823400) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206509461699) (lf 1035945568885194824) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856897103) (lf 1044926382410612748) (lf 62129856897103) (lf 62129856897103)) (node (lf 12214919196) (lf 7674737355146901635140) (lf 12214919196) (lf 12214919196))))) (node (node (node (node (lf 548875) (lf 981877086803935272) (lf 1044953874094030918) (lf 548875)) (node (lf 8633913990596238000266) (lf 1035920280117870632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 1080990361923141704) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 891789699415851020) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 5637734411) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 102266796015674) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 9150666042126304673878) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 102265185853578) (lf 918828887084204060) (lf 102265185853578) (lf 102265185853578)) (node (lf 35738356244511) (lf 8043645209526441345082) (lf 35738356244511) (lf 35738356244511)) (node (lf 990912328639266970) (lf 6125012661583527231496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 8191264183819008819232) (lf 3211569) (lf 3211569))) (node (node (lf 11342749859) (lf 1117021358502264860) (lf 11342749859) (lf 11342749859)) (node (lf 98530627489893313900199942) (lf 981890277923520576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 7969930263337716285448) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 7969876238833885413418) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 999913473868283984) (lf 73735)) (node (lf 97318390292621) (lf 837764093523214380) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1035940071327170636) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 123154362794068) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 117659958689864) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 1117024657037197412) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 7453340374375221149722) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 131953610063900) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 918836584202731578) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 6493992579054663139336) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 8486322021408760414342) (lf 1035927981128466472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880550) (lf 6125012663782550487052) (lf 136355549880550) (lf 136355549880550)) (node (lf 3441009) (lf 7305793455477668479024) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 123157517230176) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 1035947767908483156) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023639) (lf 765694407407386646) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 1117010364661170262) (lf 1237015) (lf 1237015)) (node (lf 8120705065) (lf 12214632532) (lf 8120705065) (lf 8120705065)) (node (lf 48934106603593) (lf 127555160989744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 6125057710773940551712) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 105559827677212) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 7231889363602151653384) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244363) (lf 1044928583178731558) (lf 3244363) (lf 3244363))) (node (node (lf 128104447402149) (lf 8855301938875533361192) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979607107) (lf 1117004865827602504) (lf 58829979607107) (lf 58829979607107)) (node (lf 1062978719843958954) (lf 6272631652368769122316) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3219847) (lf 1044953872617635888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 94567664820362) (lf 102263910334522) (lf 94567664820362) (lf 94567664820362)) (node (lf 62126769446957) (lf 963864884968865836) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 1117024657037197396) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007675) (lf 1044942875756363798) (lf 1007675) (lf 1007675))) (node (node (lf 1777825) (lf 1080992562758418538) (lf 1777825) (lf 1777825)) (node (lf 94905178115550791936065562) (lf 1053965470321688672) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 7674476113383164837896) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162407) (lf 7453340377673756033056) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 123151745450012) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 9150639005135377612858) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 7674701293364533772296) (lf 15772475619) (lf 15772475619)) (node (lf 3539285) (lf 8191264187117543702566) (lf 3539285) (lf 3539285))) (node (node (lf 58827831894059) (lf 1008898681950863400) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 1008926169741606984) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143398363182) (lf 7969759128750899150860) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 9060384796) (lf 7969903274725300846660) (lf 9060384796) (lf 9060384796))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305684520) (lf 127556637278278) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 9150620980841263448104) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 1117024657037197384) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 909804097925365772) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 123154362794056) (lf 1433759) (lf 1433759)) (node (lf 132503030800529) (lf 918839889314283584) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531287650886656082) (lf 9150639022727563657306) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3383707) (lf 6125057707475405668378) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1053936877918584860) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179320012783646) (lf 8633941019886220738618) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305037) (lf 7969687068957837836296) (lf 15101305037) (lf 15101305037)) (node (lf 3211577) (lf 8191291205416773091360) (lf 3211577) (lf 3211577))) (node (node (lf 10846892702916925472774) (lf 774711500521963560) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768159698950) (lf 1080969471202066496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 972852293685411848) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 1044943976610185258) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 105565331185728) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 8486340038001930223660) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7674566193072293806102) (lf 991349) (lf 991349))) (node (node (lf 10805715085) (lf 126453166162004) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 126456051843144) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 909801899774525448) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 7453376403172240179226) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 918836583665713180) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 9150503897146556252218) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 7674584199774221926408) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 7084387486198430908456) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852101) (lf 9150620994035402981440) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465768) (lf 7969687071156861091852) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359091) (lf 7453376415266868084784) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 126456052113510) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 981879282807144492) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 123152013983828) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 7453277321781414592534) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 1117012563684425818) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 20938948648) (lf 136351656640596) (lf 20938948648) (lf 20938948648)) (node (lf 66526426882121) (lf 972885279906660420) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 7231871362397781671968) (lf 3490077) (lf 3490077))) (node (node (lf 12953329823) (lf 1116998268757737500) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 8634058113476532584506) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 7969759126551875895304) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408207) (lf 1044931881713664038) (lf 3408207) (lf 3408207))) (node (node (lf 97318121808009) (lf 963862685005971496) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233316286277107722) (lf 6711574600) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726061) (lf 7674584201973245181964) (lf 15906726061) (lf 15906726061)) (node (lf 3441021) (lf 7674728344649111994430) (lf 3441021) (lf 3441021)))) (node (node (node (lf 253969) (lf 1116994971498381370) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 1053936877919043628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353681) (lf 8486511197877514797142) (lf 132506252353681) (lf 132506252353681)) (node (lf 1933532) (lf 7969885235038023893014) (lf 1933532) (lf 1933532))) (node (node (lf 1269787) (lf 100066832744476) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 128655075131492) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610379350227) (lf 6051207670890045292552) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309863) (lf 7453367399271520305184) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 131948912214044) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150469) (lf 963875879145504832) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787)) (node (lf 3391835) (lf 1044949473899970598) (lf 3391835) (lf 3391835))) (node (node (lf 90068884532267570048622602) (lf 1116985074618368040) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 1080983764853276744) (lf 1679437) (lf 1679437)) (node (lf 202317723713616) (lf 7674638245168773726220) (lf 202317723713616) (lf 202317723713616)) (node (lf 131950455947292) (lf 936856482015215684) (lf 131950455947292) (lf 131950455947292))))) (node (node (node (node (lf 1597603) (lf 1116985075625295912) (lf 936859780550099018) (lf 1597603)) (node (lf 33538124898317) (lf 864791195556511788) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 1053954470104957004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007699) (lf 936825695689637900) (lf 1007699) (lf 1007699))) (node (node (lf 1187857) (lf 6711476235) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1008911881861857344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 9150621011627589025888) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7231871359099246788634) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281468424204) (lf 105565330604060) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575611) (lf 963872580610621498) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034767) (lf 6125039683181291503624) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 6272640672762163413028) (lf 3359035) (lf 3359035))) (node (node (lf 100616656707747) (lf 837769597523804200) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 963875880085143616) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 5903633720499123699724) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391851) (lf 1044946175633473578) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122313) (lf 12214952008) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 864785691287486508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 1008923970718318676) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 738672809643114518) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 136348770959444) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 112162400534604) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 972854493581082636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 7674755346455666966554) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1053944574500093980) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 102261292957754) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 6494001586253917896712) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 7453376408669798318116) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663433) (lf 8855274917277769089064) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095364) (lf 112155823800392) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13355992209000575549514) (lf 6272613637970259607564) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3252619) (lf 891809490625151024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 131953610252400) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1053936877918814252) (lf 12819243183) (lf 12819243183)) (node (lf 62127843385361) (lf 1117015860944044116) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905775456473) (lf 792716005171658774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870386419851398) (lf 1053965467436007520) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638710399003) (lf 1035945574254035030) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 127557845344344) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 7453250305681208459296) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 119852807815196) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 7305703361494888349704) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260753) (lf 7674728331454972461094) (lf 3260753) (lf 3260753))) (node (node (lf 792726454291169416) (lf 1053934678895558696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410282221763) (lf 136347495596104) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080994218401956012) (lf 6272640659568023879692) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3383707) (lf 7674755366246876266558) (lf 3383707) (lf 3383707)))) (node (node (node (lf 647215) (lf 1008911878707740736) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 9150638997438796218412) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670224) (lf 1035945568885309526) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16510599358) (lf 8191264178321450680342) (lf 16510599358) (lf 16510599358))) (node (node (lf 50031738724379) (lf 1008898681950502940) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575931) (lf 1117019163639873638) (lf 4362575931) (lf 4362575931)) (node (lf 121510733373595) (lf 7305586267904576503816) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 882793495277371424) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1053959967663112220) (lf 1351717) (lf 1351717)) (node (lf 13691822274) (lf 1035933474257174592) (lf 13691822274) (lf 13691822274)) (node (lf 13134604253569890156580) (lf 7674737322161552801800) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277151) (lf 7305703380186586021930) (lf 3277151) (lf 3277151))) (node (node (lf 102815948431523) (lf 8855401018067335692328) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1053965465221333064) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 7305793435686459179020) (lf 132507057856689) (lf 132507057856689)) (node (lf 837761898727817256) (lf 127556503060548) (lf 837761898727817256) (lf 837761898727817256)))))) (node (node (node (node (node (lf 286725) (lf 92368305553448) (lf 7969930297422576746566) (lf 286725)) (node (lf 6862972516324592599178) (lf 8634085125178692206632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 131948912345160) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506990543024) (lf 7674737324360576057356) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433745) (lf 112155286896651) (lf 1433745) (lf 1433745)) (node (lf 97318390276241) (lf 102266795884602) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 9150621006130030886998) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 1044953870872805398) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 837764092583575580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 7527136375461634375738) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 675614718278418440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 891800694532128800) (lf 3457325) (lf 3457325))) (node (node (lf 10773348921001831055364) (lf 131948912345116) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 918839883811356736) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 7969903241739952013320) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 7305793452179133595690) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 1008900883591462956) (lf 8191327260602071187536) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 100067101671468) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7453178242589612261398) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 1116998272918945856) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 1117019159478976612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 7453250302382673575962) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 123157516910620) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1053944574500208698) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195679) (lf 720650714552205320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211583) (lf 7674593222366639472676) (lf 3211583) (lf 3211583))) (node (node (lf 127005875364007) (lf 963870387090407464) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 1008911876358930496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 7674521151578461880332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309935) (lf 1044957170749915178) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11342585993) (lf 117659959124054) (lf 11342585993) (lf 11342585993)) (node (lf 3288719399) (lf 8486367059599694495788) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378728646) (lf 1117010363385823316) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16712130775) (lf 747680008897871894) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 117657073123414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220161174) (lf 117659958689876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 936836691678330912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 1044949473094664218) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 105558753935388) (lf 1318945) (lf 1318945)) (node (lf 12953567392) (lf 8043744288718243676218) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 7969741112153366380552) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457353) (lf 936838889829171236) (lf 3457353) (lf 3457353))) (node (node (lf 3288670217) (lf 8043645199630836695080) (lf 3288670217) (lf 3288670217)) (node (lf 50032947060803) (lf 1035940071326974024) (lf 50032947060803) (lf 50032947060803)) (node (lf 129758144512202) (lf 7969714092754625363980) (lf 129758144512202) (lf 129758144512202)) (node (lf 3473785) (lf 909823889134665776) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000833945388945089052676) (lf 102263641669690) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 1053936877918912556) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 1117019159478976596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712007896) (lf 7453367393773962166294) (lf 16712007896) (lf 16712007896))) (node (node (lf 14563942551) (lf 131950455947364) (lf 14563942551) (lf 14563942551)) (node (lf 94905178124558541550665770) (lf 1117012566570106970) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136354476007638) (lf 7231754255613330292744) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227941) (lf 7969786161343779700768) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 136347495497756) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8634112156672061128762) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7231979435594699227144) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 7969885243834116915238) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 8855355982071061905448) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1053959967663112264) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897071) (lf 7231889365801174908940) (lf 62129856897071) (lf 62129856897071)) (node (lf 12214951964) (lf 7969885260326791331908) (lf 12214951964) (lf 12214951964))))) (node (node (node (node (lf 286739) (lf 1008898684568207400) (lf 972886378545872966) (lf 286739)) (node (lf 8633913991695749628042) (lf 1080956277062664232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 1117019159478976584) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 7674755338759085572108) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 9328820296) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 1053944579600760890) (lf 132503030833297) (lf 132503030833297)) (node (lf 119861130453186) (lf 9150593986731289870426) (lf 119861130453186) (lf 119861130453186)) (node (lf 3416479) (lf 7453205266386399789082) (lf 3416479) (lf 3416479))) (node (node (lf 119857371897994) (lf 94563637493788) (lf 119857371897994) (lf 119857371897994)) (node (lf 11732417495893935505438) (lf 8265006138411358617658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999919527894007962) (lf 6272586614173472079880) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 1044946174962384928) (lf 3244337) (lf 3244337))) (node (node (lf 11611185315) (lf 6862963506918730334248) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1008911876090396736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 1044949471886704648) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 1044942877098541098) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 127557845237848) (lf 188423)) (node (lf 95119232770189) (lf 837764094328520748) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1080976068271964236) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7231844335302459260950) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 123154631229524) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 119858981978184) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 9150639029324633423974) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 7453367395972985421850) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 136351656640540) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 8043699252721969889338) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 7231862342004387381256) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408193) (lf 7969759141945038684196) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707362447494) (lf 1053942379637981224) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852103) (lf 1035933474257403968) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117024664621465768) (lf 6272586616372495335436) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457393) (lf 7453367408067613327408) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 123157517262944) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 918828887084433452) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1053962166686400596) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023607) (lf 7010555464011580047382) (lf 2023607) (lf 2023607))) (node (node (lf 1252017190627065862) (lf 1008926172358901850) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 20938489896) (lf 126456051843156) (lf 20938489896) (lf 20938489896)) (node (lf 66526426882133) (lf 891820486613844036) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 7453223284083444187168) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808796176) (lf 1035933474257109020) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 9150548933142830039098) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 7305676339897124077576) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342667) (lf 7231916401692590342182) (lf 3342667) (lf 3342667))) (node (node (lf 97318121824393) (lf 9150449844055423057960) (lf 97318121824393) (lf 97318121824393)) (node (lf 99739700883462732043010058) (lf 117653516222536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 7231862344203410636812) (lf 129207784521898) (lf 129207784521898)) (node (lf 3375485) (lf 972874283917967408) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112159850864778) (lf 1053944576715079738) (lf 112159850864778) (lf 112159850864778)) (node (lf 62126769446953) (lf 8855401020266358947884) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 8855419057754612645974) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007677) (lf 882787997719232534) (lf 1007677) (lf 1007677))) (node (node (lf 1777801) (lf 1117021359777448042) (lf 1777801) (lf 1777801)) (node (lf 105015911276715) (lf 1080987068085960800) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002650) (lf 630578722004631560) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211559) (lf 7674701306558673305632) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 6711574556) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 9150666026733141884986) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 7969849198544423469064) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 1044946175365038118) (lf 3359063) (lf 3359063))) (node (node (lf 58827831861283) (lf 92365688307752) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 119853479051336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 1044928581433901068) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 117656804573212) (lf 1044946177378304068) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1597575) (lf 1035920282332479528) (lf 7969930299621600002122) (lf 1597575)) (node (lf 26941055131661) (lf 8855491090059883266088) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 1008918473160163404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 7969930265536739541004) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 123154631229512) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 105565330767936) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685304900) (lf 1053965465221365856) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3178761) (lf 7453223280784909303834) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 1080958476085461020) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691405495) (lf 9150449853951027707962) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160135155916) (lf 1044919785072312328) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227961) (lf 936836690805915680) (lf 3227961) (lf 3227961))) (node (node (lf 88859811084653856798556166) (lf 7895981175048344272936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 1116998268757901376) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 1044957168468213768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 891806192090267690) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 105565331218496) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8633913990591875072044) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 9150639015030982262860) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7969714098252183502870) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 128652189450324) (lf 11879456909) (lf 11879456909)) (node (lf 1466533) (lf 128655075131464) (lf 1466533) (lf 1466533)) (node (lf 135804653068487) (lf 909804098395127820) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 7674737332057157451802) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 102260219002908) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 963872580610719802) (lf 4362592289) (lf 4362592289)) (node (lf 14967038159) (lf 1044925282630533128) (lf 14967038159) (lf 14967038159)) (node (lf 3227973) (lf 1044931881579446308) (lf 3227973) (lf 3227973))) (node (node (lf 2751782949) (lf 837761894499958824) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 8855491103254022799424) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355549880488) (lf 1044919785340747788) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391859) (lf 7674737344151785357360) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1269899) (lf 126456052146278) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1008900880974020652) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1035951066443415636) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7674638250666331865110) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 123154362826848) (lf 12282224791) (lf 12282224791)) (node (lf 171531867521064) (lf 981902378725490774) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332287332425) (lf 127556503167044) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 7453232291282698944544) (lf 3522845) (lf 3522845))) (node (node (lf 15100813471) (lf 112155286896668) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 9150566947541339553850) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1044928581165465608) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 7453340380972290916390) (lf 3178833) (lf 3178833))) (node (node (lf 128104984289445) (lf 981877083783888936) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455107) (lf 126450682986568) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 7969732107153134878732) (lf 16175177933) (lf 16175177933)) (node (lf 3473789) (lf 1044942878440718398) (lf 3473789) (lf 3473789)))) (node (node (node (lf 385041) (lf 105562444988480) (lf 385041) (lf 385041)) (node (lf 91882494649641645491159056) (lf 1080958476085919788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670284) (lf 8634085150467459645526) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577716415) (lf 891795196973989910) (lf 16577716415) (lf 16577716415))) (node (node (lf 32437673631771) (lf 837761893560287260) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454618) (lf 131953610063972) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610379350219) (lf 6124994647185017716744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 136347495596060) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 981890277923422272) (lf 55531042021381) (lf 55531042021381)) (node (lf 1053968771877191842) (lf 7969876220142187741192) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440987) (lf 1044953871946547238) (lf 3440987) (lf 3440987))) (node (node (lf 90068884532267569981440010) (lf 8265105207707556298792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1117012562409111624) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713584) (lf 7969786150348663422988) (lf 202317723713584) (lf 202317723713584)) (node (lf 136348502523932) (lf 1044953873959813188) (lf 136348502523932) (lf 136348502523932))))) (node (node (node (node (lf 106663500660870) (lf 1116985075893731368) (lf 8191327257303536304202) (lf 106663500660870)) (node (lf 33538393350181) (lf 100067101442092) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1080976068271833164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1044953870201716748) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 9328951368) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 105565330899008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 9150639026026098540640) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7453232287984164061210) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 12214403100) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 981886979388538938) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 7231844327605877866504) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440955) (lf 6494001601647080685604) (lf 3440955) (lf 3440955))) (node (node (lf 100617059377319) (lf 864791195288076328) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 8486466149786613104704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076843046387410583718) (lf 6493929530858903093260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441003) (lf 909820590599782442) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740061023700435124228) (lf 112162400985164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 7527136367765052981292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 117654455763028) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 6272640665065582018582) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 981902375571374166) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1008918478931624012) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 972859991139221526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 7969903251635556663322) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1080966172666970140) (lf 14966579355) (lf 14966579355)) (node (lf 11806208975238779502624) (lf 1035930175722389562) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690018337) (lf 7231871349203642138632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743))) (node (node (lf 2751782921) (lf 9150422822457658785832) (lf 2751782921) (lf 2751782921)) (node (lf 12101460469257547055112) (lf 963882476215304264) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13355992209000575549482) (lf 6493974566855176880140) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3375481) (lf 7674755358550294872112) (lf 3375481) (lf 3375481)))) (node (node (node (lf 24740957921293) (lf 131953610285168) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 1116987273641525292) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 128649974808660) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905708339416) (lf 7453340372176197894166) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1319063) (lf 1117015861950873696) (lf 1319063) (lf 1319063)) (node (lf 33539064487963) (lf 1053959972763549782) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 5534653800828964536328) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277089) (lf 7231916398394055458848) (lf 3277089) (lf 3277089))) (node (node (lf 15101075617) (lf 123151745351708) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 1035930175722520634) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 7453277314084833198088) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293521) (lf 7969876236634862157862) (lf 3293521) (lf 3293521))) (node (node (lf 1044931881915957412) (lf 1116985074618269736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 129206375243971) (lf 981902372551442504) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 7231871351402665394188) (lf 62129856929895) (lf 62129856929895)) (node (lf 12214951943) (lf 7969903271426765963326) (lf 12214951943) (lf 12214951943)))) (node (node (node (lf 81605370723245044590002182) (lf 105562445217856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783081) (lf 9150666019036560490540) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898653840) (lf 1053959967663226966) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1818814) (lf 909809595483504662) (lf 1818814) (lf 1818814))) (node (node (lf 32437673615379) (lf 1053934678895296540) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124077) (lf 1080992565644099690) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 7453160220494521352200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7453376406470775062560) (lf 3260715) (lf 3260715))) (node (node (lf 55528088969251) (lf 1080981565829988380) (lf 55528088969251) (lf 55528088969251)) (node (lf 1614018) (lf 1053947873035092032) (lf 1614018) (lf 1614018)) (node (lf 1603345245796859940) (lf 7969885227341442498568) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))) (node (node (lf 129204227498147) (lf 9150548923247225389096) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 1080987063388209224) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057660081) (lf 7453367388276404027404) (lf 132507057660081) (lf 132507057660081)) (node (lf 92368037019688) (lf 7674755370644922777670) (lf 92368037019688) (lf 92368037019688)))))) (node (node (node (node (node (lf 548871) (lf 963862688294420520) (lf 1044949476047454278) (lf 548871)) (node (lf 8633859947400709554314) (lf 8855446054063609479208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 136347495727176) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506722107568) (lf 7969885229540465754124) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695889) (lf 5637734407) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 981886985562701882) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 8855491115348650704982) (lf 14698602707) (lf 14698602707)) (node (lf 3260675) (lf 972859990266806294) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 864785690750451740) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 864793388674187322) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 5903651732698609958920) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 7674755349754201849888) (lf 3522861) (lf 3522861))) (node (node (lf 10773348923201055662084) (lf 136347495727132) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 56630687899719) (lf 9150503900445091135552) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 1044946173351772168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 1008900883859898412) (lf 1044953874765119568) (lf 4630618117)) (node (lf 11068316686594672459788) (lf 1116992774689718316) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6376005711) (lf 1008918473428697164) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7674539171474529533974) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 117656804573268) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 112162400469064) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 1080992560946430052) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 12214632476) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1080966172667084858) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431)) (node (lf 3244351) (lf 1044926384021225508) (lf 3244351) (lf 3244351))) (node (node (lf 6715398561535624495238) (lf 1008906383364194344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 8486511185782886891584) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 1044917586317459468) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342703) (lf 7453340386469849055280) (lf 3342703) (lf 3342703)))) (node (node (node (lf 92368641532038) (lf 119858982346842) (lf 92368641532038) (lf 92368641532038)) (node (lf 4228259887) (lf 8633941012189639344172) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1008926169741606996) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 6494019608349008805910) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1035945571368353878) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 119858981978196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 909820591069544490) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 1044953871141240858) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732817) (lf 963875879145439260) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953452704) (lf 8265105217603160948794) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401457250336) (lf 1044926382142177288) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162443) (lf 1044953871812329508) (lf 3162443) (lf 3162443))) (node (node (lf 97318121824421) (lf 8265006128515753967656) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979623499) (lf 1053954470104891464) (lf 58829979623499) (lf 58829979623499)) (node (lf 129758144512170) (lf 720652913575460876) (lf 129758144512170) (lf 129758144512170)) (node (lf 3506553) (lf 1044949474571059248) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000834017446539126980612) (lf 102263641767994) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1080958476085788716) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 1080992560946430036) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 7674728322658879438870) (lf 1007723) (lf 1007723))) (node (node (lf 14563860617) (lf 136348502524004) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 123157516943456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 792721502729797664) (lf 3260709) (lf 3260709))) (node (node (lf 2886000675) (lf 1053954470104891420) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 9150620990736868098106) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 7305766411889671651336) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7674755353052736733222) (lf 3473749) (lf 3473749))) (node (node (lf 58826892337187) (lf 9150503887250951602216) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314768067) (lf 1080981565829988424) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 7453250294686092181516) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9060286492) (lf 1044943978355015748) (lf 9060286492) (lf 9060286492))))) (node (node (node (node (lf 548883) (lf 1008898684836642856) (lf 1044957172628963398) (lf 548883)) (node (lf 1417261) (lf 1116985074618499112) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1080992560946430024) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 7969903243938975268876) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 117656804573256) (lf 1302663) (lf 1302663)) (node (lf 106114751733905) (lf 1116994974384062522) (lf 106114751733905) (lf 106114751733905)) (node (lf 48933972369477) (lf 1117012562409193562) (lf 48933972369477) (lf 48933972369477)) (node (lf 3482023) (lf 7674566195271317061658) (lf 3482023) (lf 3482023))) (node (node (lf 119859250946186) (lf 963864884028997660) (lf 119859250946186) (lf 119859250946186)) (node (lf 11732417495893935505438) (lf 864793389747929146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 7453178234893030866952) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 909815093041643552) (lf 3309873) (lf 3309873))) (node (node (lf 11611218085) (lf 7084324435803647606824) (lf 11611218085) (lf 11611218085)) (node (lf 98531217821732469624815622) (lf 105559827841088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 936823496666382344) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457381) (lf 7453376411968333201450) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 102266796302394) (lf 127558247891038) (lf 319495)) (node (lf 130303739125925) (lf 8264979109117012951084) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1117004865827799116) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 9328951380) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 123157516910664) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 882780302010253320) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7969876230037792391194) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 864793387331960860) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 918836585276473402) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 7305649318299359805448) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 1044928583044513828) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707295297670) (lf 1080963977402253352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1080969471202197568) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582760) (lf 7010456379322219577356) (lf 131957033582760) (lf 131957033582760)) (node (lf 3482023) (lf 7674728336952530599984) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 12214919268) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 94563637723180) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192783) (lf 1080983764853276756) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 7231916392896497319958) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 119856096378970) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171531867521064) (lf 128655075131476) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332287348809) (lf 936856482484977732) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 7674584212968361459744) (lf 3391773) (lf 3391773))) (node (node (lf 10625756950164884652048) (lf 1053947873035026460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 8265123232001670463546) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 7453250292487068925960) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457357) (lf 7453277330577507614758) (lf 3457357) (lf 3457357))) (node (node (lf 128104984289447) (lf 918826688061177896) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 119852807913544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 7305649320498383061004) (lf 16175177963) (lf 16175177963)) (node (lf 3391869) (lf 7305793463174249873470) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828891648401546) (lf 1116994970222804999) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 8634085127377715462188) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 9150566962934502342742) (lf 123709085556881) (lf 123709085556881)) (node (lf 208915397509180) (lf 7453376400973216923670) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 14563942537) (lf 1117024658312331376) (lf 14563942537) (lf 14563942537)) (node (lf 105015911276699) (lf 1117015865104990304) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 5682272789415183171592) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227943) (lf 7969849211738563002400) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 126450682986524) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 918839882200711232) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 909818391576526886) (lf 3408215) (lf 3408215))) (node (node (lf 90067113590792198824411146) (lf 1053934678895657000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1035947767908483144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 7305703363693911605260) (lf 1974385) (lf 1974385)) (node (lf 123154362794012) (lf 7969930296323065118788) (lf 123154362794012) (lf 123154362794012))))) (node (node (node (node (lf 1335435) (lf 1053934681110429736) (lf 8191291228506517274698) (lf 1335435)) (node (lf 33538124898341) (lf 9150638995239772962856) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 112156897607756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 8191291194421656813580) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 6711476231) (lf 1695919) (lf 1695919)) (node (lf 7084346957107568115856) (lf 963875885588070464) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531287650886656068) (lf 1117015860944076896) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 3211529) (lf 738675008666370074) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281669775386) (lf 1116987273641295900) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 106115691405487) (lf 918836583665827898) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 693629116787933192) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 1044953871543894048) (lf 3277113) (lf 3277113))) (node (node (lf 10847144907794660253702) (lf 8633850937998068514856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127007486173379) (lf 8043744292016778559552) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108013067185963206) (lf 999873891449683976) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3457383) (lf 7674755355251759988778) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 12214403079) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 8855274919476792344620) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9150666036628746534988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958549) (lf 1044923084546768918) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 131950455947348) (lf 14026940557) (lf 14026940557)) (node (lf 1458340) (lf 131953610063944) (lf 1458340) (lf 1458340)) (node (lf 122609976533143) (lf 909804098797781004) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 1044943975536443418) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 963872580610506780) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 981886979388637242) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038111) (lf 738665113061720072) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 7453340379872779288612) (lf 3162439) (lf 3162439))) (node (node (lf 22542605918217) (lf 8264979106917989695528) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 9150639008433912496192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 6051252709085342334988) (lf 1925227) (lf 1925227)) (node (lf 3424627) (lf 7969885249331675054128) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1400971) (lf 128655075369066) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 94564711465004) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418129) (lf 1053965465221333076) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147481) (lf 7969786155846221561878) (lf 8121147481) (lf 8121147481))) (node (node (lf 14429708439) (lf 123154631262304) (lf 14429708439) (lf 14429708439)) (node (lf 171531867521064) (lf 1008923976489762902) (lf 171531867521064) (lf 171531867521064)) (node (lf 66526963769429) (lf 972888578441543754) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7674593220167616217120) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 5637734428) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 1008908577824047162) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 765686710825992200) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211601) (lf 7305793449980110340134) (lf 3211601) (lf 3211601))) (node (node (lf 128104447385737) (lf 1008898681950765096) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 128649974677576) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 1044925282898968588) (lf 16175177901) (lf 16175177901)) (node (lf 3506557) (lf 7453376422963449479230) (lf 3506557) (lf 3506557)))) (node (node (node (lf 385055) (lf 105562445086784) (lf 385055) (lf 385055)) (node (lf 97318524526761) (lf 1116987273641754668) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322190992) (lf 8855446079352376918102) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2015454) (lf 7674755344256643710998) (lf 2015454) (lf 2015454))) (node (node (lf 32437539397651) (lf 864783491727163420) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 136351656640612) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610379350171) (lf 6272568599774962565128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 7969876233336327274528) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1008923970718318620) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1008911876090298432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603345245797105732) (lf 1044942874816839688) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3473755) (lf 127554489794598) (lf 3473755) (lf 3473755))) (node (node (lf 102816082665643) (lf 963862685945610280) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 123152013983816) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723467824) (lf 1044931879968833548) (lf 202317723467824) (lf 202317723467824)) (node (lf 136348770959388) (lf 972885279034245188) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 872488965) (lf 100067101990956) (lf 1044953874362466378) (lf 872488965)) (node (lf 26941055082509) (lf 100067101540396) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1117004865827668044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 972854492708667404) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 126452897726536) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497287824) (lf 1035933479626129472) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 48934106488855) (lf 9150666047623862812768) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7674593216869081333786) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 112162400469020) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 1008908577555415098) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 7305631303900850290696) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506491) (lf 7231871364596804927524) (lf 3506491) (lf 3506491))) (node (node (lf 127005338443943) (lf 100066833006632) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 8855401031261475225664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108013067185733798) (lf 7231799293808627335180) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457387) (lf 1044949474168406058) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 12214919252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 864785692092792876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 1035945568885194836) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7453232285785140805654) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322647) (lf 112162400665676) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 765696606900404250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293463) (lf 1044946174559731738) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1116994970222805020) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1053944574500307002) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 891802893555384356) (lf 3293511) (lf 3293511))) (node (node (lf 3288670245) (lf 864783492264230952) (lf 3288670245) (lf 3288670245)) (node (lf 12101460473106039078920) (lf 981896874993221704) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13355992207350703931434) (lf 7305631306099873546252) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3408249) (lf 7969903263730184568880) (lf 3408249) (lf 3408249)))) (node (node (node (lf 24740957888517) (lf 136351656640519) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819226795) (lf 963864884029325356) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 131948912345172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712122600) (lf 7674701301061115166742) (lf 16712122600) (lf 16712122600))) (node (node (lf 1237129) (lf 1117015862219309152) (lf 1237129) (lf 1237129)) (node (lf 33539064422427) (lf 1080981570527821910) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272279) (lf 5682227753418909384712) (lf 15101272279) (lf 15101272279)) (node (lf 3293473) (lf 7305703374689027883040) (lf 3293473) (lf 3293473))) (node (node (lf 123708011454609) (lf 6711476252) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1053944574500438074) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 7674638242969750470664) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342673) (lf 1044942876830105638) (lf 3342673) (lf 3342673))) (node (node (lf 1044928033423917192) (lf 918826688598081576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129207314784459) (lf 1008923970718318664) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929871) (lf 7453232280287582666764) (lf 62129856929871) (lf 62129856929871)) (node (lf 92368036757532) (lf 1044953873557159998) (lf 92368036757532) (lf 92368036757532)))) (node (node (node (lf 1187979) (lf 1053947875249963072) (lf 1187979) (lf 1187979)) (node (lf 132503030849705) (lf 864793395250855994) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1080981565830103126) (lf 1728595) (lf 1728595)) (node (lf 16510599358) (lf 7969930271034297679894) (lf 16510599358) (lf 16510599358))) (node (node (lf 50031738740763) (lf 1080956277062172700) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 1117021362663129194) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7674737335355692335136) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 1117010363385823260) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691822274) (lf 1080969471201968192) (lf 13691822274) (lf 13691822274)) (node (lf 1892455) (lf 1044943974328483848) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 7969786166841337839658) (lf 3375457) (lf 3375457))) (node (node (lf 129205167038635) (lf 8634058103580927934504) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 1117015860944044104) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506789224625) (lf 7969876222341210996748) (lf 132506789224625) (lf 132506789224625)) (node (lf 918826692020633640) (lf 7969903275824812474438) (lf 918826692020633640) (lf 918826692020633640)))))) (node (node (node (node (node (lf 155659) (lf 963862688562855976) (lf 936857581526843462) (lf 155659)) (node (lf 8633913991695816810634) (lf 9150593959243499175976) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301381) (lf 1053968763756265544) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085497268139327664) (lf 1044943974596919308) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302667) (lf 9060384840) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 1008908583326974010) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 9150639020528540401750) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 6125039693076896153626) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 94562832187420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 7896071256936496496698) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253801626) (lf 6051225685288554807304) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 7969903254934091546656) (lf 3178801) (lf 3178801))) (node (node (lf 95119098552483) (lf 1117019159478976540) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151012419) (lf 963875879145603136) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400238163494748198) (lf 909801898902110216) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7674728333653995716650) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 1080958477629521964) (lf 972891876104011856) (lf 4630814725)) (node (lf 97318390292645) (lf 7084387488397454164012) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 117657073008724) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 12214501448) (lf 1499315) (lf 1499315)) (node (lf 119311441748167) (lf 1117021358502264932) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 128655075131420) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 1116994970222919738) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 6272631650169745866760) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 747687705479266340) (lf 3277119) (lf 3277119))) (node (node (lf 8486285992611741450374) (lf 100066833236008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 8634085138372831739968) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 675616917301673996) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408241) (lf 7969849220534656024624) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 119858982379610) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8855301941074556616748) (lf 7449485359) (lf 7449485359)) (node (lf 44535523156041) (lf 119853479051348) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 7453250300183650320406) (lf 2023655) (lf 2023655))) (node (node (lf 5570256915) (lf 1117010364392734806) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 123157516910676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 909820591472197674) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 999883787054333978) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 1008911876090232860) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 963872581550260282) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 747672312316477448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 7453250308979743342630) (lf 3195211) (lf 3195211))) (node (node (lf 92919941079177) (lf 8486367057400671240232) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979639883) (lf 1080976068271767624) (lf 58829979639883) (lf 58829979639883)) (node (lf 129758144315562) (lf 6125057699778824273932) (lf 129758144315562) (lf 129758144315562)) (node (lf 3187075) (lf 936845486898937904) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672361) (lf 1116987273641623596) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1117021358502264916) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007707) (lf 7969876227838769135638) (lf 1007707) (lf 1007707))) (node (node (lf 1319049) (lf 136348770959460) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550600218) (lf 1035951071812173920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 7305766425083811184672) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 1117004865827602460) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 8855491099955487916090) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 7453340364479616499720) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 7969903258232626429990) (lf 3490133) (lf 3490133))) (node (node (lf 58827831877675) (lf 963862685006069800) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1117010363385823304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143666798638) (lf 7674611223571009454092) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 9328721948) (lf 7674755369545411149892) (lf 9328721948) (lf 9328721948))))) (node (node (node (node (lf 548899) (lf 92368037249064) (lf 999907976310145094) (lf 548899)) (node (lf 26941055131685) (lf 8634112146776456478760) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1117021358502264904) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 1044946173620207628) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 119856096297032) (lf 1695879) (lf 1695879)) (node (lf 132504104607913) (lf 105565330669632) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623812) (lf 9150621008329054142554) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 7969714100451206758426) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 94564711235612) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1432179870104141854) (lf 8486367067296275890234) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832853197) (lf 7674539163777948139528) (lf 14832853197) (lf 14832853197)) (node (lf 3178809) (lf 7969930276531855818784) (lf 3178809) (lf 3178809))) (node (node (lf 94569275629730) (lf 774711499716657192) (lf 94569275629730) (lf 94569275629730)) (node (lf 98531217821735768226848774) (lf 1035933474257272896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1044953869933281288) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506533) (lf 7674737340853250474026) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 102266796335162) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 837764095402262572) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 8855473095452583051340) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 7453205264187376533526) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 126452897726548) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 12214632520) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 909801899371872264) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 1044942876024799258) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 102259413696540) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 8855355991966666555450) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 7453223270889304653832) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 7453277329477995986980) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 1116992774421282856) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 1116998268758032448) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093864) (lf 7453178237092054122508) (lf 136355080093864) (lf 136355080093864)) (node (lf 3506545) (lf 7969876242132420296752) (lf 3506545) (lf 3506545)))) (node (node (node (lf 614411) (lf 12214952036) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 963864884029227052) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 1117012562409111636) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 7305703369191469744150) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252047977422446598) (lf 1080983766396960858) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 20938948672) (lf 131953610063956) (lf 20938948672) (lf 20938948672)) (node (lf 66526963769431) (lf 936856482887630916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 6272640670563140157472) (lf 3440925) (lf 3440925))) (node (node (lf 10625756967207516225552) (lf 1080969471201902620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 981886980059775034) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7674611221371986198536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490125) (lf 7969786164642314584102) (lf 3490125) (lf 3490125))) (node (node (lf 128104447402121) (lf 92364614467624) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385855918090) (lf 123151745450056) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726093) (lf 7453223273088327909388) (lf 15906726093) (lf 15906726093)) (node (lf 3416479) (lf 7453367415764194721854) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161729912970) (lf 1116994971229945914) (lf 112161729912970) (lf 112161729912970)) (node (lf 91880723694654925561987088) (lf 1035922479141126188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579089) (lf 1008923970986836054) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941725) (lf 7674737329858134196246) (lf 1941725) (lf 1941725))) (node (node (lf 118757994446984) (lf 774711497837576220) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911211163) (lf 126456051843172) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 5903633718300100444168) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260711) (lf 7305793446681575456800) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 128649974677532) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 105558754000960) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 7453367386077380771848) (lf 15772442819) (lf 15772442819)) (node (lf 3359067) (lf 7969930279830390702118) (lf 3359067) (lf 3359067))) (node (node (lf 90068884478223274941366282) (lf 1080956277062533160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1053962166686400584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 7453277316283856453644) (lf 62129856716849) (lf 62129856716849)) (node (lf 9328951324) (lf 1044949475913236548) (lf 9328951324) (lf 9328951324))))) (node (node (node (node (lf 1597579) (lf 1080956278606266408) (lf 1044949476315889738) (lf 1597579)) (node (lf 24741897609229) (lf 9150666016837537234984) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1035940071327039564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007715) (lf 1044949472155140108) (lf 1007715) (lf 1007715))) (node (node (lf 7600842271574581133446) (lf 9060515912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827497320616) (lf 981890284097585216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 8634112177562782056544) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6272640667264605274138) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799962124) (lf 102266795671580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115691405471) (lf 102260219117626) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 6051252706886319079432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309881) (lf 972865487824945184) (lf 3309881) (lf 3309881))) (node (node (lf 10847144907794593103878) (lf 9150359772062875484200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 8265105220901695832128) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108013067185963174) (lf 127552476528648) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359083) (lf 7969903260431649685546) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 12214919240) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 9150422824656682041388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 981902372551442516) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7453223278585886048278) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 136348502523988) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841255) (lf 136351656640584) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 972854493178429452) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 891797395997245466) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 102261292744732) (lf 10671579287) (lf 10671579287)) (node (lf 4362575905) (lf 1008908577555513402) (lf 4362575905) (lf 4362575905)) (node (lf 8265145767599913156766) (lf 6272640657369000624136) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211591) (lf 7453367401470543560740) (lf 3211591) (lf 3211591))) (node (node (lf 3288670247) (lf 8633913988392851816488) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 9150666030031676768320) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 6125039685380314759180) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 1044943977012838448) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1663115) (lf 128655075401834) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1035922479140896812) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 1080987063388209236) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583256) (lf 1044931880639922198) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429905047) (lf 1035951068658057312) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 117659958804566) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 972891876976427088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 747685506456010784) (lf 3211553) (lf 3211553))) (node (node (lf 12953329809) (lf 117653516124188) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 7231916385199915925512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244369) (lf 7453367402570055188518) (lf 3244369) (lf 3244369))) (node (node (lf 128104984289417) (lf 92365688209448) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 131948912214088) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 738667312084975628) (lf 15906480301) (lf 15906480301)) (node (lf 3539325) (lf 7674737351848366751806) (lf 3539325) (lf 3539325)))) (node (node (node (lf 647199) (lf 963875882702389312) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8855491092258906521644) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118928) (lf 9150593984532266614870) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2015422) (lf 7969903249436533407766) (lf 2015422) (lf 2015422))) (node (node (lf 50029725442067) (lf 92363808899100) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816283967642) (lf 1053968768856572006) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733439131) (lf 7231799291609604079624) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195179) (lf 1044942876427452448) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 117654455762972) (lf 15235113123) (lf 15235113123)) (node (lf 13691822274) (lf 105559827742784) (lf 13691822274) (lf 13691822274)) (node (lf 1603345245797105700) (lf 882780301137838088) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490139) (lf 7010555475006696325162) (lf 3490139) (lf 3490139))) (node (node (lf 129204361732267) (lf 8634040089182418419752) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1035951066443415624) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856721) (lf 7453340366678639755276) (lf 132507057856721) (lf 132507057856721)) (node (lf 100066833522728) (lf 1044957172494745668) (lf 100066833522728) (lf 100066833522728))))) (node (node (node (node (lf 2483101701) (lf 94567060275244) (lf 972888577569128522) (lf 2483101701)) (node (lf 11068316686594672508964) (lf 963870387358842924) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1695823) (lf 8486466156383682871372) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6125012669280108625942) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 136348502523976) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827363070096) (lf 1053947878135644224) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641372183) (lf 1053968763756265572) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7969741122048971030554) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 12214501404) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 102261292859450) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 7453205256490795139080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 7305658340891777351716) (lf 3522875) (lf 3522875))) (node (node (lf 127005875314855) (lf 918834390816620584) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 9150548936441364922432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108012517094375590) (lf 7305586270103599759372) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162479) (lf 1044953872214982698) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205152082650513412) (lf 12214952020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693858444) (lf 8265006130714777223212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 1053959967663112276) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 7674593214670058078230) (lf 2040055) (lf 2040055))) (node (node (lf 14027071633) (lf 1008923970718318603) (lf 14027071633) (lf 14027071633)) (node (lf 855784546461073558) (lf 1035940076695896140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 972862190162477082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 909811794506760218) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 105557948629020) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 1080966172667183162) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 7453232278088559411208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 7674755351953225105444) (lf 3342663) (lf 3342663))) (node (node (lf 26940786647049) (lf 864783493069537320) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1008918473160097864) (lf 1663051) (lf 1663051)) (node (lf 130307900334251) (lf 7453205258689818394636) (lf 130307900334251) (lf 130307900334251)) (node (lf 3424633) (lf 8191264192615101841456) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217805837) (lf 136351656763512) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1008900880974118956) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 136347495727188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712122584) (lf 855766399954960406) (lf 16712122584) (lf 16712122584))) (node (node (lf 1777815) (lf 126452897726564) (lf 1777815) (lf 1777815)) (node (lf 34638576050203) (lf 1117010367546851414) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 5903588682303826657288) (lf 16711885015) (lf 16711885015)) (node (lf 3326241) (lf 7453277327278972731424) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453079184) (lf 126450682888220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 1080966172667314234) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 7969786148149640167432) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375445) (lf 7453376409769309945894) (lf 3375445) (lf 3375445))) (node (node (lf 1044931881915957384) (lf 8265060171711282511912) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 120410416439491) (lf 117654455763016) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929839) (lf 7674593209172499939340) (lf 62129856929839) (lf 62129856929839)) (node (lf 92368305192988) (lf 972881980499361854) (lf 92368305192988) (lf 92368305192988)))) (node (node (node (lf 1187975) (lf 1116998270033264704) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 102266795786298) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 1117010363385938006) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 8191291199919214952470) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 1116985074618007580) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575917) (lf 1117024661198012528) (lf 4362575917) (lf 4362575917)) (node (lf 122610245001371) (lf 7969669054559328321544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7969885240535582031904) (lf 3391789) (lf 3391789))) (node (node (lf 55528088969221) (lf 1117015860944044060) (lf 55528088969221) (lf 55528088969221)) (node (lf 1671365) (lf 1116998268757803072) (lf 1671365) (lf 1671365)) (node (lf 65428391780423) (lf 891787500392595464) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408225) (lf 1044931881982099498) (lf 3408225) (lf 3408225))) (node (node (lf 129205167055019) (lf 9150566937645734903848) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 126450683117640) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506990739664) (lf 1044942875085275148) (lf 132506990739664) (lf 132506990739664)) (node (lf 918826692289069096) (lf 1044946177512521798) (lf 918826692289069096) (lf 918826692289069096)))))))
set_option maxRecDepth 524288 in
private def p30653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459c0f9518b849e463c6868ea71c4602940dc918aa31f093c016804b024a466416f816503e61be437b87b90f921bb439190e1231e453a8ccd1991ef50e8e01b83a2a333093c0928e471a9a45560dc9154a27b07cc363d13d0d8d465e127802d024a453c8c890e0a31b06dc8c651959ea63e946b38e5b048602940dc90ed824643b28c9c3311ef5464637687b90e49463e198918d8376356a8c5c12921d91d2e394874a8d831f1c3604045806201128c4c131012d0df600c837ca30f059c0c7518581aa12fa8c1c4410b3d065e01681968d5f168c022407b8d5e01ea362c02d0d8946060608439012d45fe060917d8876025a8acc01122b21a8288ed11d00c945ee0eb8044a2f317bc22f5177a1f21cda8bad13f029d45ce0148040a2e3092487047478f921d1a8b7c05504aa025a1f5c05707d545b6145809687df015c1f7516b806a095c04b5169808244240a75167800600ea8b2c0c501a1458e0f9800b02014586042829ca2bf0074032515d884200a41a683ad0715456e3a9845e8d671acc03d51598f721a0a069c0d30585455e199830ca09f0b8482746a98d5201ea3d9c7cf0f6618828aac0a521d9454e2fe829ca2a300a40da801f0075453e16f830aa29b1a5c385514b869e0e6a8a4c0a30372090c876c029222a1dec37881910016000c876511580521a6c35e9114a20b441487047278f421c9a878c07b21e2053a362c0c50246013416f81010196442c36250f7802201ec87b86808e671ee4399473f8e521cfa88ed11d00f51aae355807aa28f44240a5514581020a528a1c6970d41032e06280caa283120c28b84eaa1b700d486d41ed809a07b289fd10b0db144f63d086faa277018489cc6fd0ef61a9289bc051016608bc034513582b6157a344c6890eb944ce12b81a4a263036c1a1468f8d1e1d9a86dc25721b51dc63e78770a123442c37c47bf8f821efa358c6b100f51d863e787608deb1bd4848826e8337066c16047198162440a348c6910e3144be0579102a25b07bc03d90f70ded44ae3e386f4a2531ee437651098db21a5e3dc869681a300ac03d910901a1449e3ec87188d3f1f2434f504f8c4219b482787b0a1d318848748786a24b420c2bb47d18fa219b288cc04d005a059488c81ef0dd6448e3e486f6a24300b488c511f8236044403d8063223b1aa43e3869c8d1301ec34486b28d5b1ab403d511b80f60e2c35687398f721ce288cc1650325441688286eea22f0d3424f8390a1bf007404d90dea20f00ac883511580760004065470d8e1a01ea889c06104de1a7c888c7c90e11443e0629106a21b442403d5107a20e01ea885c7b90d71442635c87b90d59441e3579105a112032a386c6b104e21a1e343870ca207014403451018f8e1ad286fc03b00f6437c34950ff8f421b1a87ec123019543ee3e386e8a1f31f2436147358f8e1cd287bc7c90d5543d636a814ca1e7052c03d90f1a1be1b52877c6bb0f421bba876c0cb007643ae35a87c70d2543a63ec87b0a1c70154871507f80ae41fa873c02b0195439634386f08f331f3c3cc50e384ba081a870c1650321437e3e386a8a1bb00d412f90db82ce069286cc03504be059c0d347ab8be61a3634687aa821f014c08750d782b60d120b9c17102e618ba347c68f0f89435622b8540a1a7010c07750d181ae0b12867c6390cad433607c8114a197195c31890c98d161ef285dc0bf02bd1a4634887cb8f9619b23e6c63d070a12822a2c66d0a8a42ec3e650c78c8a197a862c54321871dfc345c68b0f9a19b2860c16b003542fe2a1863508fe1e043b18490a17b1d8485dc7cf0efd42e62878670a16f190c26f865e8f6b1ed431050b588de180a3b1c7c10ec542ce31f8676a1631684857c6410cb942b63bb87850e3942ae3af876f8fb21dba3ddc76f0fb21eea32dc5a10cb542a605e8294a14f1284852c75f0ed71f643b550a3852609fc04b50a184ba080a84fc25b040942762e7850f07ba104a23dc7bf0f821e02239c473010a11ea84dc635099211fc247509985e60bdc84bc05502d20974102509586320bca260c3570981424e02b843d06ae0fba848c7c70e0d423e220813f096a14da846c3ab1af9422e39d90898f421aea2c4c39d0b121634317508785520ad283dc64920f54216045808f0035420e336878b0f821f420b5c16b02da18ba840c037087a0e6a83fc43f07dd41f62888418a0f704d429b50798842118283bc35306aa0acc31750758a221072839c07f011a057a838c5d70ce141be31f865ea0db10ec23c506b8b6641a62d686410cbd419e01880b903a20112832c03103aa0112831c18b0035418631f86470b51130602b843d07cd12ee26086250975154e2a98670a0bf152c338505d8872416e01b834f0739416601880bb0089415e21c839aa0ab199c1e2905389d24146336876f209f1f643e5504d82de080a825c7bd0f131f3c3c450498cce411e10f90458cda1c0c3d687d2a087175c820c5110ce140fe3168625033e0b1281ec62d0c4a04dc09c82c298eb199c1e284ee98af40f462b84cb18e940f626784d5188140ee5c882ff14c940e613485f4a06f05bc12d81aca06b40d426784d116e940d65b884d9172d2b5681a8aa909b22b5281ac4cf09a22ab2819d0330592269426789a2a0672a542678a98935b0b244d6503184d2087a32bc6310cad40be2288457184d) (ReplayFast.packedGroup 6 0x448c0f7820d0e310c2e89f909e858f083489742bf857e189c16341f19d363d4c7a38f4d05be092c1858ddd042607c437d872706624282185ce9b1ea604947a3824b05be3d343ea8d3f0d6a3b4c19a830b0e4a1c4c0e182ca8d6b3a6c35a80db1c791f567a98f4d01ba459a37bc0290ded1aee12086ba8d4b092c35247d38092444a3e7c04922391f2604e911e8b1300dc2c447c7849644423e0c42b222d1abe01886ae8f7300dc8bd47b7806e46023dac11d22911eb6024915e8f4b092488c47a3876e423201dc029007500fe014803e807b00a401e45bd8cca16f22ddc6650b7516e633285b889db199c27644e98cce13a22bcc6330af104060258100832300b40c84065809201920f7c04d03dd040e0258102820f012c083438d805e0e321c5c02f071501860248060879b013c1e64389805e0e221c8c02f07210e3e017838e820b012c0824193805a064a0cac02d0329033601580cc819f00ac06743cb809e0f2a1e7c04f079d0f4602783d080c7012403147a188a60fea24ac6350929124e31a8492892318d424841f3809a07ca171c66905c513be33384ee89d7199c27542e98cd20ba2173c66905cd0b9633482e4891f18d424741f1809a07c23cfc2ff206115ee319857a8aeb18cc2ba45778c6615da3c5c7c10f691e163e0878a8dff1f3c37f46cd8f9e1b32341c7b90d051c4e3dc87128dc71ee437146a98f8e1aa233fc7c70cfd1d163e3879e8e631f1c3a2472f8e621cba38fc7310e3d1c1639887048da71cc436947838f0a1e0a3bbc7850eed1d9e3c287668e9f1e143a746d18f0a1b423cec7ad0f391e563d687948e9b1eb43a647438f5a1d0a3c6c7ad0f191a163ec86848f2f1f643cb47938fb21e4a394c7290f491d76394875c8ef71dec3d147178ef61c5a373c77b0dcd1de63d087788e2b1e8438a46db8f421b6a340c7c90d011b863e486e08cdb1f5c33647b18faa19b23a8c7d30cd918863db86208d0b1ec431044358ea210d2008c68500211a0e34180108d031a04008467f8cfe0042381c0a300521c0a850c2df024a092c185509f805a45c2840c0c5005643f2832c0352265415e3339140a09b015484f503780aa4282390c03720ad0f9e02b83e680df014403741a5806a06921f4c05707d10fb602b83ec835b00d40d641a9806a06a20d3c035034d06ae01a81aa84170154105420380aa080a102c0550409081e02a82068dfb0154826420980aa08221cec0370739036601980d880d70144035406d80a201b2085c053021504260298108821b014c086439f806e0e7a1d0c03707410e6e01b839a8cb7190432d46f586ae4202376c0bb20c91b2601a90368d73103c33840699e4241947b540418d7201047a98fa51d523e04121804b02ca036c77480a900d237dc10981b706721aea034cfa501b63ba40548ea902363e040b2804b048600b402880dd1ace06e406f8fdb06721aec10686f71fb202d403446bb8dea07ba020c6b922c60104376824501b61aec74d8d0d1b5e3a8c74581b90092084c0b281ef0d9244ea35dc1250d7600b437e8d4d1bca3b6405281b9003a0cd40888703a28e00ea37ec04b048a0b7c0b281f30dfa06e489e46fd848a347c37e8ce68d77012c1228f471a7e3b4c6ee82df014a044400e82130d7501068b180410ddb3a9c7a681879ef6012c16f824f02ca1bb2020d1630d7200cc0208ea31e8e3534092802d014a06e406d8ed9066a037c7cb833f13362a7c0ec8187220602d47ca86f78a7e0edc8b4418780a208d40c385c90de315bc00d46e98d261f1c390830e8dbb173c338430d8f5a1c0a020c24522c61ae48c5830d005a1bdc6868e8b014a06e408f833501be3aec87086f10dd21dec3e3869b0dba1c3c020814f2333136416946f782ca013412282df0ddb07cc37c87b90dd90c3669f8e9b1da6070c12280a5024a0b7c19a8029009a1bdc0f9800300761a4c3e3872106191bde19a82450dee1f24391830c8ddb1bb4870c02d231a43828c7c40f0aa5462e06d86b8a2c7037435c514b8bae08e237ec09f04260444352c04d05be07cc37e877b0d4a44440008060a277091489d513f8dda1ee48cc513d8df21ee4376802d048a438289dc0a9066a09ba888c04d024a0b7c89e8100a20b052c361c04d0db61b5c3d087c90df61b0c8b146c9a2221bda35dd13b03e11ae68a586b91ea63e947c08e5b1d5203140918243005a06dc88246b98d763a9c7a68f7b1ca2012c16f824f02ca07cc37c87b90d72032a35dd19b0d92462c7518e471bca027c35d8ed9066a044409280cb227e052a35dc0b70d75462e0b2804d005a09148c78daf042607bc8c586f88d9309147a38e9b1c7a3774026812505be031410981f10dfa1dec36481010222039c769519ba2ce466c7518e47015e1aee06586bb0f421bbc0168245036e06440b08f2920ca3e628cdc165005a09148cc918b8f721bb48c55199809a02bc37c81ef232b0834881518f82ca013412282df03e61be43dc86ed005a09148c5c1b721c1032e092802d0195459e74d8e3d005604947a382df015e09148a786f90f721ae4065514ba2ce46547544fcf807600848a58fcea2cf462c7a68f471a7e3a6c35a8e3ca29f013402881f1041a01a235ac125014a00a416f804d048a032c35a86bb0d721f1c3d087b90d26459c37d872503e209948a751678052013488a877b0dfa)) (q (ReplayFast.packedGroup 6 0x1a1c36a826f02960834088912f1bc90b1e0348041036e3a8c12186b5015a02947ca8d4d058e420435e90e5032205842f08f288d6b01040348ea301ce1ad46a642bd857a0ae431746bb888239da1c3c441070d1ad612181b721da036c7234195a10243bc0ca45e18dda3e62163c0e11c8d0106034816504861ed403480411b5e178405481b70672059402686bb041a0b1c6869103016a3ae48d7803b22e600841d68eab223a3ac22f0c069008206dc6d7816504861ad474544b58d2610d687d909e870f12d41d0404180d201046c181b70152013419c8cb51966046c121802d22ce3eac6738f0701be38341c380211bf610d48b986930d3643ec3548687224209cc2f08e10886b0ebc88e8e00870f02a408d86f702ca013435d8211048600b401d86930d2a1a6434d90fb22561aa436d8687224207cc0a7827301ea14ec2f086810d160e1c21a4fab836e03748b34f07836e02a419c82431e0e052a6c1c04100d2444c6c181b9023602a40b2804d048646c419c86bb041a440c04280b51fce46848d79133007645cc01083ad2026037c7f4901b1ffa0d3c7d550139cc644747364fe7867239d47f380df20253f9e0dc80a9236600ec8b98021075e3f9c88e8ffaa36702a40268243005a1a4c34d90fb0d521a1c89082730bc24062884c3b70a7e45cc884814ca36306e48a051af8486467a8d6c441073544ce054853d2265360e05481b70672059402686bb041a046c8a08cfb220602d46c080df1b0614fc899d133029d45c68b8909ea2771c543775113808201a4163c1b7058e44ea888c2172225417600e809b222101a674d80691e8d3eae25a839a8f4b02d41248165005a00847d5840b00da08340f787a50df2448c2be86970d5641748b983831f6146ae21c8474a35317dc33851a7849246968cf803aa34702d4206806aa3430edc8b9919f9f9e1a4a8cec34f06ed46660b5818ea2c7109c7e150f58d5243d28adc6a922b544ee0548165009a0ce435d513384823c1e7e786d4808301a40db80409de3373c3768e0e808301a40b2824122c602940208f071de236fa846c0db22cd3f3e0b291989e0f01048b180a500d2059412080db22ce3bc6109801d1f9d39de25a83a2808301048b180a500d2059412091411c5e39dc05a8f0501be3c1c1db919b22e539de8a08e2f014a037c783913b041a01b484f90e50d3600ec8b98021076e3c142058ef08d8f040436381f28083458c0348041016204cc052816504821c6406d80e9041a44cc0f7832f0df21a5c8b991411cee42341db918aa3371a4c8ccd0fb03211c9639286f89e170d241c54ecb9d961bb4785519381ba38ba8c7c5e71b0d103e207806ca28f10348a09146a317450473a51818c9219d28bdc72f0cd945c637791698e2a0b2a8b3d1411b41458e03491631a3e03748a4516381ce457e06d914119f545268a08e2ea28f1ae473a5141a13e43bc840513b82ca0904870c1ef0df23f56894819080d33f5476980692276438289fc76f09d144f68809080a27706bc19c80a90236090489c8ddd0222052c36b869f2246084c030800303dd44e605780448fa7031408d86a12216439a28cc76f0a3213a2034cfd51da602a40348d3f0fa600a4054811b0482013419c9133041a44e40108f57220602d47b2911f22e61a4c34c869b0d521b6c343814f089a09ca89cc02901520904026803b0d261a6434d86a90db61a1c881814f04e602d42268f64a2670904026826f0d761c2c0018fa4a23f0eb47af911d869e0dea88cc163003e3f3a034cfd51da602a403487d39bba044419c8213048201343e980030d75445e2e8823aa227008c0b1911180c244e40f740699da602a4057833900d2013410781630d753f567ea911101ce4382888cddd013e039c69f801d21fb036c8188e3ca1d7109c7b650e1838634fa846c06b231e057a1aac35506a618ba818c03b21d642027eac0e71a7e070c0738d3f014a02c40208fd51e4201ac81880e9007645cc7b38021076e3d5c2058f64a0631a6c34380b102660904881806b041a08d4137832f2082057a7eac0a50482007c10781631f9f07bc37c8fa58d2e00ea383c6490dd3149433a41f1881a19c20c3c16303de060437186f8808307c40208fa51d4e3dec12582df024a05940f986fb0e4e0c42020c18703e2010437487071d463e046f28ed9024a0cd408882bf036e03746a6801d0e051ba60f881b7008207c43838ea3030e0afc07086e88fb302fc23a46e99f0237946a691930dd11f563a787b08dd3007404f8243024a1ba401d470783e2090c0c381650e0e36bc3dac2130f6a07ba383c16504861c1c3dac6f9225206dc0c84725a252427a383c1f303de0b7c1098df6830f07c48b187071f4a061c7534707a2c607c402087251d463e046a68125037202943ea8ed9066a1ed472380df1f2e1bdc7ca80b50e0e000c01d869b1f9e440a383c243032243ec38387d922053f3e34387d9841a44ea3eac0db057d1c960f8824322c600b4020804d0e4a1f546b38ea91dd206e405287b50236427c72d90e500661a6c358841f01ae037c8b98fcf1fb60ebc7ea47d582ca090c3ea81b91a3e343419a87d785be42840f991230e451f560b28243213e1bac37790e522461b6c38a869b03e60b7c6868e8b014a0cd43da811f1c46037c8b9814f23323aea392d18d02ca090c35ad09f0dd6) (ReplayFast.packedGroup 6 0x1c54067814f099e0b4a10cc24902ca085c0f786f922520b1c84f41058492059489b912f1d2608340d990e081c302a41248165009a00b402080e10936061c2a78387195e32c46b38d1f05be1f1c35286c303e6031c10c814d0df6448c87f86ab0f9614640824387849244441c390671e69153e12481650222347c77482df03e61be488580cb2325126e124844782ca039c6b382df03e61be488580cb06210e1e36280dd0f4a38ba188c0db19f5038e163914081c302a4124816501c2061c0718d671a3e0b7c0f986fb0e4e455a071c24902ca0c44897820d008a059412481ef0df244a40d7909e81c3038c054824902ca013401680e11ace339c16f812500a207cc37c912322161aac065841f19f600cc8c440e1815209240b28041070e37dc16f81f30df2442c06580e11b410e1e1248165226e44bc10681ef0df2442c89480e106f2032c71b81b3213d0de68408e5a81c702a402080e31ace339c16f9137220634bc119827505ea171c0d989b681c709240b280e3062337dc16f81f30df2442c06580dd1b41061e092811b1dd1038e8978275008902a67a3838700823a6c7a380a91a7e061c6ee831101c63b4c08d849b01360074014804b088e03047b28379007a1a4c34a86990d521a7c36d8063089205321bcc09b003a00a41d983ad1eae3d7c1a7855306f21a741f88062888f3d1c0208e9b015234fc0c38ddd0622126c04d80e31da6046c00e80290096111c34986950d321aa434f86db083e018c0a683f10a72112423a8f64888f111c08d849b04b2026c00e8029009600ec0d78f6d052a083482e806100161a7435186c10d521b6c0818433086205342728f691ebe14e484787d31c79111e08d849b01360074014804b065e052c36c86d70db61a5c34f8f6b007a018c223838700f5111e1f8841f088e3d9406085fd08ed038e0208f470152061c6ee8311070e3a6c69f833d017a126c12c809b003a4444790854f01c5154e02590eb0d51038e24d809b067a02f412c801d007606bc14a820d00c21a8488590811c7a154c0718f668a9f1a5434f8061041a3aaa24dc25901360074014804b02223b4c05e833d0266057c07480db1ece38f409180c50aa61a4c34b9101019a126c7b4854f1eda3d94213824d0d59154e01d803d035e0edc14e86f71ed50c460548d3f030e377404d801d1e8e3a6c0208f5304960b7c09283111cee3a9c361869d0d2606bc0308063007a08341f887231eca154c0608ed30e0605341978539052a025423a4553815234fc7a38f530496061c6ee809b0622007474d8e770d2600f475381af0d3a018c030820d0e463d941f881250052012c02080bd0aa6025420f829500f61c9c7834553817a11d423b85fb0aa51c8e1d9911f1ead0c4674d8f47015234fc0c38ddd013604447698f53024a0b7c125802906223d4c09282df0496012c391872721f2448c03d81f30016041c2728e509d573aac14a4f2f8a9e057a783c32f2141394620f8f6d084e10cc7b28f690a9e41ec33b4187815234fc0c38041226e07047904187808202a469f8f47030e39447694edf82820cb2753ce770d2600ec00080030f8d39de16f824b0d8244ac753800b03e5394605180b3226e3c84881820d070e44620c3c041016602a469f8f471d3639447a98259067a44dc790801f1cee01cc0538f65030e083414a829b0bfa0772755c1d31ed53a9e16f8125020139de00f90fc9ca334fc89b8f21003e02cc12582df229e1be434b803b014e3d9438c91a31bdf08cc33847a584960b7c19987028def17f47b240a9815206bc02086e38172011235cc317012d02a674d8f4701ce3b4c0548ddd00821bdc04e811102c6008c10b80610d421b8c0c040a980823a6c7a380e71da61e947a9811b017200c402891371e42058c054807301563d946c18f6901ba03ac8d18e3d1ece031424d80cd0d6e448c0f7820d0d7201b26c1c259028245fa054c05104b2046c05c8031009644bc89b820d1e42037407581631c7a3d9c0628387005607bc37c912322161aac066841f093602a404b4d5b8ad2172265ac11b1967012c015910e8f4b092c16f83330f4a3774088809d0e051e9605c833305be092c8a786fb0e4e4282381c11b22091bde8338f208bc3174c3384387849a3db2054c1411ed101060208ea71ef63d3412480a91ab646348a08e510e063b7c05183871bde00748d243878146046c0258249005a0e1c7d885e10d521a4c01d91730f4a0eb47dd43878146046c0258249005a1bdc7dd87a500763f0c34983870d511bde051811b0096092401691630ded1c0e7bd914101b639421c3c24900ee10cc3d28fbf00760e1c349857d21f64482054c0411e9a3dec1248ea701523b7c38181af03663f0479786ed1f7601140578def0222458c055811b009600b435486ad0daa442c0a690810a7e39440728fbc8e0701047bd8f4d1d4e450406e8e508def1ac4872909e8bc310c47e140a9816e02a4163c1af008902a60208f7b1e9a3a9c8a080e11ca101a61aa837a808301a402081b71d460b1c76c811b067217846a680a91bca102e00e81110e0502a612181b70152046c19c90ed1c8e1bdc2058f948def1bdc3dac0df1f2d102e05480b5220601ac106840b04de3e1438580211f49178676c85e11d451ad634882e28bc3090c0db83390bc2420406e8e468bc3046c05486bd2202))) (q (q (ReplayFast.packedGroup 6 0x8cc2074187835e061c6c24145828a07bc04e81b31de107be0d98eca828b051404e80ab1c1505166df80a11e0904968b3809d229103ee3c5877309d10386099833d02be44bc03585111bdd01de07080770152059401c807301f6359c68f82df03e6049437d40fb813203ec163914101ba396a07dc16500e60b7c36281f30df61c9c06e80fb1c5d0386054803900e6111a03bc0a902ca00e4039849b0a9e01dc6df8df7028a1f5a03bc041015200e4039913701c234bc0d9807681c301cc04c9103041a05940f786f92252126c2a780dd01c2427a092c72701f70ccc85040e182ca03ec0708165226e44bc10681ef0df2442c1bc80cb0d4903866fb80e11b4103ee0b28d6719f6038616f80cb212207ca03bc1651ace0b7c39281f2807302a4020826100ee331c6628ea301f606ec10c81251bca007401d86930d2a440434f908100c2391c01c817901b63b6408d840b066e411a01cc077008202a407d80e11d4606ec0928de5003a00ec34991012102391c10c86950d3e0184106803901b63b6408d840b065e0b4c0608f9522121ed2169c6930e8a0964169829b052a005c04585ed03ba168c2fe839d1f363e547c68251084e16042f242d38236012c01686930d2e44048408e470616107c35682511f3508660dd8ea3024a379400e811100763b64349910101b60862092c1bb016644dc8818f29041a058400f91510d2a040e3708180820305840c040e181f601dc7518cc5015201041308f81049e04940dd90ed05a6391c0708de5003a00ec34986950d8243ec34f819100160e0c030810102060b6482443838222036c76c40e1849e06ec07082d382c2466c8a840fb80ee03ec0204219a102391a07dc0fb0dc63532082c2a7056903ee6a681d71f31038689b8f2880ef02a4020807701c203ec0828218830f03048a9410583760b4c07dc1bb020a049c08d824902ca0134016818707061a8c6df8f09003a00ec34990fb225644840f9857d01f619fc1a38f0d0b021aec77d43838706061e0828123024e092402884491f9e1a4c01d91730042061c01986c71b0612d4059805104b20eb4809830b226e3d042208f38896b44dc79f44498492467c8a84105837604120f8c4271c2104160f8810486231094354410582ca092408281ef041a12d401d8311004200746fd8e0f03a610d60c7801906f50e0e1248fcf0d2600ec00e908c8623454401d801d1b9d07c60dd84b503e10c2e019813d012d07c60dd9151226e02cc02882590dee00cc09e81f0830f44dc37b40e180ee038402080a9030e08660dd82191b5d0b4e21a869322a244dc7494187837602cc1248165213e1bac891919503dd038e32485250cf1038603b80a90082038405980bd0182061c0718df71dd23f6408881bb2282442472d80df1fb508be00e83b307f200f48a1806281c7061c124816505be07cc0dd810481c301dc05481bb00ee02a402080e301c2036c0c340e1815201dc124816501c204140f982df1bee086600e91a6820b0924026802d0df2448c34b91290d5600ec8b99121083e008400e83830afa37ec82d8e0081c301040548077020a0924070910283a3173c2e4410584920594026802d05be07cc37c9123226e1a5c89486ab22a200ec8b99121083e00841c1857d1e6e416c79c40e3849205940828e5b05be07cc37c869722a200ec71b801d01c5041612490ec81c744dc6d040e1841a08bc88c8f3480ef02a402080e101c6343428c80770366419c7494077817209240b2810500ee0474745833d213e096437586f322461ca40f7820d053617b42f38ebe820b0b4c1858daf017209641248165213e08643758e932246074408242d3865e0cf474582d301d63aea185c24902ca0c2a071c25904920594026802d01c602e405980bd0182339c68f8d810222046c2a981af08920c4435586b122461dec0f7820d052e17b48c74449817203046c080bd1a3e0924026802d065e11222a9c11b0622154a224c14b0daa1aa4188c4271b0d038e12c824902ca013401680e30622347c08d86b7035e06cc6978d85226e339c088844902960cbc14a829d041a17f40f78d871b02448c21386aa8893013436b86d52246112435446b781c60c4468f811b04921adc67d813d006609643618ce7022244440f88d2f0fbe074c6c246c382361b0a188c0e306221ade12c824902ca013401681232102450435b9089035e3614891807b089307bc10682990bfa361c2138d80820b112414a40e3820a0374073824901c6444416390670def450471b40e38222038c717410581ce037408246ed8b9a171a361c05103e1041608291670366419c6e741058d860412363d1371e811b0e1248165220644dc10681ef0df2442c84086a5836638da0f8c097083e154a082c6a304b209240b2804d005a440c0358105041a08cc0a081ef22461aac8a08e79084a07c48c546a38236048c717455384920594026802d1faa1ab2224c20d03dd0416018804d00a244bc04b820d083e44b2070c0a904920594026802d0082038405c80b3017a03046868d671a3e339c0c38d8105be044436186c703e639dc0a6800122461a74355844900c50386054804101c23aa40828d0c8a33037471143878e2a1b92082c1051b5e039c745811f0492013401682191d2603ac75d83331d7a1bb43dc8eb91d6214fc21190f085a7427c37790890db6) (ReplayFast.packedGroup 6 0x1e143d448478f0a15da417c05100aa0a0440ec18d046d011e023882e8fc71a2c30c84908fb718b415a46f18cca3c2443546ab81ce0d12348c5110db9190e323867689b7131483741478a1e051a205c40b1b460fcc6ce440b87ea0fdc73243c98236102a0a3c08b00fa015c028801706f6105420d85f708f1011e0238861103a051c425883f216e210c33482fb0c6a0a963d887671bdd0a8e23f8490828f011c43081198c7e0176270865e80b7136c3214047828e207437887e31096011c79f8846808f20fc17d86310cd203e4240866d0f961b4c3b787970d4a13ac023883b00be0462023c42b01f21f6c17d8051008e01540298f410a22216c7a6885703ce0f246d58e210d22016c02e812b0c3a0a9415185bb0d02177c3554f418a223d027b4c28f21ad3d9e0ad83429e9b015c02880170b9e3d327abc36f0ae920e63b3848e8de320fc40e84d51eae1d9c3788613091e213c1b688388de3135417d86310cd21bc27b2c5690b953c262e68f089ebf18ac15a4f5785f618c433487b09ea714542854f3f8a1a3cfa7a0c5d31e813d361bd841a9e8f014402a82891d3d3d0602b805108d6106279fc05700a614842834f39878a13a279bc48109213cd62b281e7078a16f2797c01d00753b2e28a8678997b1a6438a82d4828f051c04380d9216e21822f8c7510d1a17c2348c66900aa014c1748cbd0d213a7e2ea823a9d1f1d44745c78d0ae91eae3d587509b6305f46f84d118f3a16ea0a3c08701b2051c182840e906715942bb4147828e1f8a412c66905f63a2a0a3c833105e021c06c80db01ba037c7948707108e03e4197805100a6212c7658e8f1a2236c40a3801d1d3d2036412828110193ca602b80531e5d3c2602b80550b8d36b60c6823c906720bc3f182fd0c6219a43d887770ece20bc784808701120cb43f1883301b2015c028805301b6037c41f8f3506f21444423883b01f212043528f291b593cd6765884b02923bb2797c4850a5a142a794c3f709253c2606f8f089df7056c77d4e9f9d3e0b2c01d87170d353a7e044801500a606bc0dd81a51d3d3c3683383449e13021c06c8ee9105e036c77d88471d9618c433487e3107e0bf475d4f078f7a195a77dc5250ab13bc623c84189dd3015c02984850a113b6600e803d22861eb2765c84b09aa20fa75fc68f09213aee2408eb18f721f42755cd1f091d3aa631886570f7a3a9e3c4868b0c2e15da751c25b02de069a74cc1c5230d3a4e12b8167038a069a4eec9eb13ba0dac4e744a18c22186c2504e8b83ce1ad273cc17502ee18ba73bc1670392069a72dce9b07ee3a62080c1b50201394605e8135012d391e12a82271c6f05a41014e2f9c5e35840dd8f509c5f06dc0e18d44879f00cc1e74e198aca15e2398c30f012e014c17b467f8b96173c1f343cf806e12ea0f8c1f11c3210b470541f389ce0f2a0f8c42103e1003e12c832c800b10b42db824d01420fd4031869d22561cc41e683cf000a003c33f80fd03e50c3e02a825d012d092e2b5864f0c5d065e1258165032e46441874e238bde09ca708c4a91c1f11041d04357887a0d5a700c11d221a033a14fc13905de09741964297853e020c14b4dfb92660c045824df7898e42fa6f8c5630aed37be23f84c709211e4e3c987869bbb121428246cd8d9a1dfa173c66d0e3e0b9a6e7c5cd0ce10d5e1ab839c9b7f15d43c2879a9b0f05e415a4d6788ae35363a8868d0be9347e3b387b08c87190c32f4d0d85520bda67dc7610f1215d430d848e998f0a9c3ef4cc58ca20b0a658d045044532be3a8879d0b791f7e32880d705851f5e28783dd0a051f4e1ec85028f8f1dfc2a047b98ec612423dac28f06891e96369866c8e8b063408247278c4a140a392c50d0ce11c8e13c916c8e07148431286748df7148433a46f785120d12379c1fd0b891bc686486568dd70aa417846e38512180a36bc3050ced1b1e0b482048d8b013c02686b68d870c6433b46c18602045e0a481168d7710ec23880968d6f15942de46b18ba219c2352c48109dd1a8e324867c8cff013c21686a88bcf143c28445e587d60fbc1a890748aa702fc797454f814e026c0528df08a3304d405f917c813f15a42e14065813e0fdc0128064896b12d47da83b51f5112d61d483af1f5d126e2428502889304dc084444789fa042a207c6490ced0e0e12c85e105310de6242850d0a3a140a19bc12f02110b4e050802507f20192163c299012a11da119c5710de108662b9862e83df096414d41458c9619d203bc35b06b218ba020c4090ce100e60208039013201dc0a28d4d014e026c7ca81ef1bc9032e06590ef0321051603b80390082039c76c80ab1f2a02746f2809903dd02a60d98161032101de01c8099008201dc053809b01523ae40f78dae815300e403b809b014602a40a28dbf037642320c3c1bb213d051601c8077014e028c04c80a9008206ec0a281ef1e09051606d806b228e462a092c35506ed01de01c804100ee3434092809901ce3a2c05581ef1d7104966d7809d01ce3a2a070c1b322e101de01c80a9008201dc12c80e1024a339c050809d1b02347c19e818701c20494673809d22be347a092c12501ce0512092c0e701ba0492070c0e1043206cc89b8d2e843302648a08cfb01b6347c05581ef1b01038610c80dd01c1086604c82c681c3026407091490156462c0f7d1a30ce2)) (q (ReplayFast.packedGroup 6 0x194406b84bca40f0a3c3015205a1460d12901c64523ed4806235855685230a4413e8096a3ff193c8f9504da09a42ba8fec63f0ce947ee2d390eca3f3189c32e4fd986ba3f628fbc5a70cb947d61b78e8f8aca199474751f38b4219728f8c78521f147be32790ae9963017c65851ed80be1ec43a783fca3d71b4c397814906020bdc17880f1060a045c19d805904c208ea8f4c7670929479e2228556a3cb0784057823ea3c710dc30151e1889e36fa8efc4cb09ae2f8a68fcd1f0929477623f8eb0a3b732542638c7ea3b30dbc85651d7829231428eac6650aca44927e0c6650aca3f028e9c6490c5d4746320859ea39f10dc2ab51cd8a2e43123e3c7851c3111ee2a1847b0cad1dc63b887c6a397121c00d51c981e21a928e2c3232389471e3918602a38b192c33e5163892618363b3878e8c17458c305860d0b7a1dd427751638f9632bc3b79162a387191c2cf51c189aa135c5fc51bf89aa135c5fd51bd858604dc08551bb817e11e28dcc5631d1d46de22b90c2a36b159c65740ed81da0d128d9c4c5218d46c6060829ca35f05242a251a7899e13645e550ab89021a94855848ea34b0db467d87bca34302b48ad47bb8f76195a3bec76f0ef9467e26a8494a33703640775195a2de0d028bdd17b0675464e1b6909aa3230e6c2cf518f898a197a8c6c4c9181d462e26984c717c538060158e00995f199465748478292430a3cdc8470f35462626984d5180945fe26984d5181d43fe31990fe822b052408a5173899a30fa8b6c4d3098e2dc28b3c289068145960a485470d9a04528aac16f04b6082a889c63f0cf1442626984d5098e2f9a87fc6650aca32ba1bac34b06e936fe1b58dbe9c4702b471141978252065a065c24f019543f612191549a37111468d50cd85fa43327f3c5d12225059601681649f1f43f487f4127824e3f9a710c50f1c41040600f81009df7137477d422f814208ba3e0c02f0f813d3609d91088aa714447a64135826a154a3d6c09b0f5913f609d84fc8de319a437844478276111a37ec25b0df93e1e7c78f870752353a8b1c61b09dd457e2298540a08b411411050af855a0b022d2c5a5215d455e18e8ffca2a718ac2cd467f8cfe17128a8c62d0589453e15482f2a1b7071486d438d86920e328a4c0b500d9451e2968ddc9bf737ec17c82fd128544ce17c82fd128943e61b78e189a370eb468d47a3a112362c3d18d8ea11343e4844512f86de0db44e6512d82c2093c0c840af815e01aa895c169031d1f3e05084270f9d44a62b6801aa09b05bc82651238c9212e2890c0a3007505160a2832ca23f173c2b783db0b8544660b381aca22707f411c5111a22222a426788a4a223135426588bc879716041e5510f8902123a886c77f0a8d430e8618546a21313fc0854d1d8aa219c268dcfe507664012340c25104923e4a0b2c04d02ca1a0267ecd1b1a420e9468e4689874a33f2230c68908c11a3e3478656a20b18b431384c2a1ff3f941da9008a1fb0ea41d78ff2a1f30ebc1d690248e131b8438450f39afa0e9c6ba50ef8baa19c2872c11d029d43866c083f719d1432677783ad1de5422680283b72011033639d873921121ab400380cca13f18a431184be836306c46a247c98bf216ca2cec04b0f9116662ce86230b313a1e08e8e86a12300241c8505d87ba170a42cc647213d205e091916490274384876905d1026169c85290c91091204e409906f09be4384876905d006e00d40188013214a212441e884108ae21642d08851109a0dec1c2836d21ca35b2409d0e121da41bc262905d1016200426f8817101e2014409836d08fe42443e650ed8c7e1972875c5630ae943960dd8f54a1c3429441b48178b4a168440b50c988ae216285fc01306f5205e3fd8457102d42b623f848ea0e741cc07750a58c8a423a82ed05d20dd4286047807f08f2174c23a4d618c8a19720d8c1b11ac1427e01b80350b394246852848ea11f00d4019908ea0bb18fc26f86750c7e1974047808d0a6e01fc82e847908ea17de2fb90b8a0bb18fc32e803500664174847c2a7058942367b687c6a0f711fc3e685410ed61df282ec031002620dc420883d20ba41ec1c288510b4a1fdc426837b03760db46b8507b907a20dc01b8013109a0dec1b68fe0a0bb20dc01b80350062004c7b08d4107520dec7ac505b806a00cc18e82be8e670d241d38388879709440c9437588420fcc1e583750e661d22823d0850739406e2b48594a027047c19990f29ffb192c33b44fd89fa043a7f4c17303493f9e27381069fb7121c7ecc35f0c5d3f5603f807d1f7f0d4400d4fbb8e0e3eea7dec15d08da156a7ddc63b0c6e3eec37d8c6a9f7718ec56e86150c6e184c7dd8b9d1f7e0c141918b4905f23f0c28a8fbc9f9f15a430a8613013e17141df81e309d242b41714fbd9f7a2d227e1c6370ce93f063a8879d0b713ef67de82e50e3a1ddc2754fbf8c6e19da3bac79d0ee93ef607c897a9f772b747d8c31d0ced3eae32386749f4b19443174f9b86da3e662b285749f2f035c3288f849f1b192c18e86789f0b1214281835709853e061b585749ef704cc1874f6d89a63d061b68cfa9b3b0c0c6ce4e2187ba106a6dfc5630aea0fec3a7878e9b3b017c3a8874d07fd1f562b28dbf0b711e863ea87a09ab7176c2b385b890c30bfc0be82650449216e02b80551ab5215e0bc85768f53) (ReplayFast.packedGroup 6 0x19bc20a41938766008401e40038dde1a6401d80030325205e0258816a68318cc345533f8cd218d417c8d1e9d4f18cc7534277850e09dc04b532f8a1a4cba99ec18d05692b6e96186428547046457e870715b62acc31d84d10cae1ef43b082a315994cee0ae9330a6730bfc134833aa66f19a417e868aa66b063484353338cee4cc6190831f012d4cbe290855aa65b05242a1532ba3822f5426c8c54a653171437e859ea63b4c7414c53279f1e363a776c27d0c090cc61988fa706723bb2992c43708e949ae327859aa4cf499c935532380fe023c23a52898ca24a22990c23d047e09e410552f782ce43427dfc2a70495087e0f3821e9e634bdc26584d716e13cae02b8fbe9bd305041794dd39ba63df46f982171e61374e6e9820f043a37a26e9cdd304263caa14ac07d01120a5298fc255040d3e962428fa4a62b025498a531d84aa171298dc25504054c660f382e2a527020494951458122451298bc25905294c560428294984331b46108c86a60b4c1458e84d7166d4c1626a9304a6270a2411f531188ce180a987c25d04154c2e1ae83e6a09318d48245267a4ce13649854cc581ae4344662825f034d4c36220839ca5af127c40b4d5d9aba3eb41d48fb2a4534b5c9148c4ea6172a9c55684d5156d4c2632792ff0c5d4c1e1a79300a60b136458b530394a6135452653018556006a97fc2af00354bf621d84749f6f340424f8d7c9caf395c24f8fb6a5f73e7c7ee82df1d89482606b92090976121c1ce526ba4d62b42934d26916fe2e4c2698ba8a4d349a426b84d516e90cc619883331dc51f8e31a87e2a5f3113c1b484d31fd91ae624184ee862b0c5435c507f89120fa283ed07d0bca0f4c83f51dfa3be2f542688c3ea5ef2dbc2688b86a5eb4bd426b84cb17b54bd661b84d117994bce1b68e8ea5e319342cb52ef8d8e1baa67bce6519ee0eb473052ed8c4e197a975c34f073d4ba623484710e614b9e2b285b898430f146104c6b890211fc63552e58646190a971c63b21954b8696482b4a5bf120423f8b94a5b70dbc96d52dd8a4a3eaa942d2850f954ab69568224a5b70db45e452d986de0db45de52d78902120c62152d58bb6084263ac3250ced11b62368465012d1dd63ba8c74a4a3199492852d38c9a18bc894c56b22514b4691e801aa59f00640c752cd8a2a19d2965c51521894b260c4801aa58f0efc27452af81d24aba868c65121a148ce243856b246543e61b791e921f14b16243824aa5873eac3008d830bfd4a0e3b79272a3ab4a0c3c342158a6619d2108c63304221a2c3e591d50f4e1e5c2f9820f0b75084610887a70f121e6441982150b7547c6319866523e14b0623f9230a097195c8258832a57f1d8424852bd86de0db45e352bb898a1d9c88752b786de4ada89fd13f0f0d4ae61b7847f107243e295bc36d177d40fe06b903f241144261b784c722114236269908ca56b1e143c052b3898e476270cc36d1d551e6e9518e188437114c86142118aca17cc108821b0f3616ea946c26906764a34951879ea56318cc74745bb8aca16ea957c0db097d4ab638287908f531ea42fa508d88ae4232688c7510aca34421eac52f07aa141a955c43f0a6d4aa600c848aa54f0c9485952a586de3e628f8d1f10fa14a8e0bc9086a543134c916529f86de442294ec76f0f0d0e8e03b83a2a53718cc8ea529986de443c94bc60d0af548c61b79230a52b13142484d5b877e356a949c09308e94a460b49086a51f1ebc2a0528d860a078c375528b890e474a944c4870c5d4a1e16489cea3930efc8e447ab84d21eaa828d05124e54a163b784eaa5071dbc9385281a16e2f923d7c7830f5d49fe229844f17ad49f628a8305222549ee1e284ed24f314548fe527784d2099c4e247e38a821dfc3b087e28df310fc1f4468386d2426a0f6c1630d061be40f6525782d2495a93ac5151f5549ce24084eaa4e3120463a526f8c263aaa625c6670cca312a936c639159549ae57684d3156d49a65c584d916dd499e56384d71559469e1348d4c9de3014402b807d01163bc2884c47f1d5531de018803301dd133663b9109234e133263bd26924ce31da934cc3918b213445e752678996135c5ee4c7797fa132463b44cd988613345ec5265806200d40ef4771a0ae145c3b85263887e47f2930c5670bb616ea92fc05300aa0bd292ec0850a6d496e31d8a94a4b30c641a14c918cce1994648441b883602d423c525784aa081292ac0950a6d494e18c8678a4a31f2c3b78c74a49f18b4312924d86460b0a618c3c518614136156904ca4970ab419182f2a4930ab419182f0a433199c90c5247855a0c8c325904ca48b03a41a15243899e13645f1524184fa076291fc04501dd413682682f0a47b193c2b6c56d0c5d48de3148625246d48ee17b82f304ba081291cd04b0cad48de0d0859e822f017c08b523586d62dfa919c64d0c5d1b8e2ea86e2a46320e47cc522f88fe48b61b68f9b107320e43c7522b890248a623f8c6ca44f042c17b50ab86de42aa912c77b0e79488e2628eaaa44316542cf85a30349487e1b7836d178948761b78eaaa437134c1b6848ea42b10dc90a521989023aaa90bc36f19f547be0cf91eea02702ac809521588d60faa909c4d515c948062889200a3d347a43c752118c4a19e2907c28f0681483632782c48a0314043174eab8c6a3aaa905c4852413)))) (q (q (q (ReplayFast.packedGroup 6 0x13d4085469b88ee500c838410184aa4fd2066c6950dc20402006c6e70d350026211811d075612740668009001903361d5811d093a0332785c423074a3c2a8b4d1690d31500e23b851108f14b5e21792d6a80310ec91ec54d0a6d164e1f783e90a1e14122c8c5910b2618ba91bc6750c46170a157c2af246e48f20c3d0fb030d4ffe2c0838a871313f49cc40cd819a0e229fec169044e081273cce7904154fee049808108f14dbe052936ea7f31afc39f838ea117422c067473389321ccc28d87790e754fde24f838ea7eb089c14c53f3827a03629f8c42106960f328d0c5ef23414fbe01880b9012d4fb61aa801aa7d7059c0e381a68ef7072c022475b8ef61d6a9f4c1c7230d4f9e32593e5864619da6b9d3e51ae60eb47f653e5874a0ea46c44b518cca2d429f1c5d5050a4ee29f0cba309aa2e329efc4ad094e18ba88cc1ab223207825a8c6670cd22d429eec11d093a033a76cc5270ce91d5604d8ed888bf0fcc22f85b70eaa1d1c1e653db8ef617a29ecc3f106fd117e1f9845e81970584065484786a20dea068c301108d003606880cd001a0e22792cf25038235129ebc2f702720bc20a9c1530ab94f5605a840d25f94f4e18082f9125d4f4617f8301120d4f3e1d683a51ae94e362e686631e124e348fe85ff0a2a153440953cd859221f29e5c14921994f2614781e0918318c4862486b8cd2199443548ab9156132c26a88c09157229c26788aaa78f114c2a353c588fe132c2484dab83ce36aa6d6c05100aa36b26d5c05700a20154029805f1bca36ac1e280f910d5219e333866910cd45ee17c917aa7871e9486653c18a2a3e3288bc05100aa445a9dfc5d110b53f063198fc0905f1f044178046a77b015c02a8f64a2ef189c31585949d3f067c0ef40f580a2015474f40f381e603d487b51538c4e454a6a3c0eb0cc534de69b85b71a8d0536088814c9a1b497c9d847c180aa014c68641278f8245dc09353698c8e406a2b6c6470ad9179e24485e726d2140a91cd2391f313f9e0fe8fe7047b08f49ddc0b300d54ee60c68238a76f14b48c053b5a746421a9d9c59f0dea170a28fc51f0ab5450e8a187aca7633d1c02353af82b6138a9d6c59f0b5d101620280b5086e11da874d0e90ae944460a0830e832706b40ec40a7814e064a463d111118d4eae62f918919294e9e26b93a6a7532fd48c48bd0a74f136462852f18b664bc29d2c5d1273d4e8e0fe8201031d4e362e685ff271a18029d0c31921654e7e2b485c4a73b0a0c11f539b828214da9a1c26126854e662cf9397056e18ba0b8c25f21ba06940b882b4a72f097c7f4539586320d029c9c2a1056947be19191ee843f0bec10f539199f63c1a0b9c17304be0adc0d2538f85560ad23d4c1c103861ea42bd4f518c9214d433c4f43887e027a6f4c13b1bd106fe3238596836306fc0d88d32837f06fc0dc81b51e6506fe79281bf1ea13cf6014802b005e33e279dc123023633ba384c7091e7a109c79d4709884610c47a14181814a09040b1801f041e06fc1378709030101ee01480a5048201ea9c6d1fd1b0642ca9c5c50d02154e26337823aa27f12042b2836f0aea0f1489f53879f36135c91c50a7a15a11fc8534f3989063ce2280c50105ed4e162b48eeca707071c0b382bb2703097c0d242f583c603c416f82f516814dfe21c83a0a6fb4df40d981bd1ea14df679981b71e494dee99886788c17199430540bf8aae02fc2ac53798c6a1a2a9b7c01f26dd4dde00e80231a654dd673c8202a6e704e41778108a6e339e481b536f837e00ea214c34d08520e2a9b6c01d00794dae040809308ed4da609d8108a6cf0aec19f5365809a012c6d55363884e10c4701517581720d1212dc11d22ea439a031c1110046018a0b7c16f04b606929b0c5d504714d7e28685210a09473e28f91cf0a05465618a91950dd54bde06b80ee8a87145c2a1445f8842117a8fcd1f90569331615392f719894d763198ea90c22183c892535b82f204129acc43f07cd44ee316862709790b36896913b05994d3e91c857aa693478c2e1534587ca140a9a1c5650f1a1e749a485769a2318cc688517d8066006a212c42b084a10cc80c5179815a45e2259c4b3095e39e2852c17303511cce21787329d9702ec018814122f9081e103820302ee170a46dc0bb0a9a4bf246bc0b5080a01aa469c63b0d1f1a3c6f748cb85fa432a45ec7610e8122a61828eca912315a43794879806a00cc15f484981f2415a411c14324b1202e1d48fee8fdb429446d934311ae18e442488bd006e00cc9ac87ed0c5a12fc262934f112222a43de876126aa232c887836d11a51fb69ac90a511b621e44058849117a4d0c46b86390c6200dc019933d056a234c41181790fda37c4181878d1d521d442628667268a12fa9acc8490c9222f29aac649006e00cc2429354a6af194484753558a5a130a424c8492686235a9a9c64b211d212642490a511b604140bc88d30ac615dc3c687c311221344867535185421a129a7d0a50cae236a9a6c47f26973afc32b53498b7605e40f18238a68f17541448600a68b121446553439092193c847487990f2416c42446f38ba21bca43cc8790592236c852d0a51091125e24b9111116e131c46d411586020452711c2471c453bb62e685c49c43168c77643d58a1e0f52377c5cf1c41105e322805c819b00ac0664415882e) (ReplayFast.packedGroup 6 0x14fc7164ea5823a439a0a6cfb51dba3a946f6853f029942b626584d513e5400632781670b2a15ac00d4fb38846109c2109000929f00247dc4335929e127419a8fb2929f397424e8fd69297285c4cb82691395118e21385ef08c5251e21893f8928b4f7424e93f88e87031412d4587838244821ddd1b1012a517a1dcc667237106d6322918f082e251c85b8945128624fc0da894b2162253c22b947b215a1d843bf92790a8106d632290b7128a250c32f893f0c7a0e141dc894f240623d44a4947706da158c3b2878d0e861e542bc83bb036a161a1dcc417128e42dc4a28943127e0e1422b83b928f70db44a4547989965142a3bc94309be24fc8c989449f6f010c0ac80c29e7711c43014c8998ae327464484c718d13a1e36481d89c4f3edc6c94e1f9c3e046c0918e269c3f3a1c70f4ced9e76341408e8cec83f717442b881fb0b8951d62a68472a8e735ec2ad50e38dfa438c1604c2993c6017c47e42ed82720bb40844c179786305c1b68c28a47318e491c547186320bc2a37cff91f1616dc7f54e3589ae13545294121824204ac71a4e41805600b4720546d808a020c0d2546b8062006a52ec4d109ae297215dc2bb219951a631286230a0a19bc2e24c2b983630aaa33c3031455468621391a0826304f4098834322895196084810d011a143c1ec9300a8c70a9c034546182ce00d402a816f054e4fb2356c04d04821ab2a2fc0c108f150de4d289af09aa2682a04c34126774cec1a247a58f4a0452956c2ff04ca05f4956509b86de47a47ab48bd8c4e18ac2cb4419a20610621dcc4c9213622f41dc51e78ac63e021fdc51523ce0fea796d4210b3d3ae631993368a77120407c86691e5a3ac429d8eb8a4e7168c42c477da4e61df499640b7816e01129fbc6311d1d45fe22b80d09adb502412f8d6c9e5f026c797451d86d2134c68f44bd8a3a4802224c4850a5a451c3248449097908de0e69155046d3e168bf8c9a9bbb37747c2519f86d2467a6eec4ab089237729f8c6270c5a39e2731c62b0c4e45542cb45099cc614229eac66f0b85053608d814ca6db15a4a1b45e7885e4fda004c0ab00110f661ec85e680f7013403d4063813a018a8e7c50d239d45e62139178a69317349a4485990b2190a9b2c3f327e14d862eb90b8a64308ac895477b81721dea989c54b27a94b562b481bea587026c9b652ab85124d82896c1b322594a362ea93129f7b14447de42158c920852913c5cd013d46460249364826f04dc087516585fe4a328a8c5d5264108463328210a0630c048b2411785fe045a7f1c64123213f8633292d490b321649614d7b8a1a489a27fc4ff2555053604e814c832b06ec8188073032935ce288855e8dcf04ec3734d6d8c4a45421d7cd6d1ae60ebc1d583a71ae135b66bd8d6d076a0ec46bc4d6d9fc20edc6b64d7b9af63f8aa2ec5d7268506ae12f81aaa89f158c265944ea8b73eaca0f8642a8b319a48bd539186de13549c854578c621f4486587850c223e02937c61f05c9178e937941484c7098c2f185f28d470c1435154558ac64acc3068f56a8a71a2c22b877f259a1502841d0831b61514631c90caa89f5114856544d8c6a3ac2a25d445232546f6325924b055a0c8c8de544981f24a12a23c3010fa151163068574a8870c0c3e84d7b9af6400aa20c52123f950fe05f84770aad50f686686c905e1437e024802921bd50ee298943b0a0e140c09c9210a4a7025c2979253287719bc91b52538a0e140c08486250c52494c8e2867d053e172aa1cc52f0ce950de04f85cb0ba21bf2a1ad05f0ce24f5411f54338c6618d45e8543183b2433612f81ac8d9b43343668542a5db4bb415a45b9878a1dd42dc542f863a375293ec6350cd245ec93e90c4a85b0c1433e520b8a5a482a7cbc52d0a1e3e5aa15c52d090a1f5aa14ccc50209509e8c38104a84b0db468f52bd8156441a60dd2bd17ae0dac60d530788fe18ec9a5492d8cca359a482c6471db1240e496890505f2240a496c2ff05f624b2897c037260d347e31a8d1e9cc70424086813b0a050fd66b883f51add27862058e6293bb44bc4ee89e0a847007401180251a55508603b839aa83f097c76f49dd93ba44bc1b489d6a25f44bc4ee441d883a143c1f784149d2f191c33c4da99d9236dc10b8ece886f36a474b82171d2110ae21b83e683e710ac0f9541d80fa021c0af53c383ce4982968c7d10c2e15d2869c15721a53c161538fbf25a13ae617e93c29c173c1475c81111c15506e058806a9e4b01dc1cf4d339e4a06ec0d98d32a0bb173c82e54198032447c104541787ba1bb256dc5a115b5505626a90caa82710348d4541185de13f2956d2ad0aed4e2e9c58670a81f174c820540d8cbe131424a4c378baa0a243034b95833e4ee25a1c7070c762b4c31b8677063a2e541918b4305f218c432a8c372817184c3078eb0a7730a9c8684dd5854e04141a08e990581084e2e893b8841f084c6fa8dd5041e37aa955c13b25555026312862d058535ee6b983b31af5501e2b485a88a7b00d429e51ed818241b28e4c30323d932c61818cb09eff188c31381fd1efe472417b540589964762828c28106893dfe2e881fd0b913cce1ee81d0816b02d4881412f825e042a796c667043b18d4828421384263dfc10b8f32842708741098f2c862302ac18853f58b9e027a29ec16727d9146e29e851a8dcf)) (q (ReplayFast.packedGroup 6 0x39741c48e2480f313142ae8079093210bc5ee88bf074e3804732402b8a7200aa03cce7f2052385424e843100923802015c4c50055001e0188167038e51b4022807d019e131406e947d000e14e4015d06f0999001e0e380450176001c803803101064fac03e816728da40042c5864f005610b47fd80790ced00ae01881c7008a020c9f5807d02ce51b480080cf01ba02ec0038e6f016e3bf408e91391c06012401580650b16193c04c90671c021aa465986d51d6643940a68334800f071c022808327d6059ca3680cf01ba44e4833864f28c6019405d8099016e03946cf8dbd1c1237b46fc802b023a14fc9b183b108c61d5c3a9910b0d52001c75240e581ba039473980e5019e071c0b3946d20ce011404193eb0c9e518c2be8099016e03747308e2d1c9e0ec4094c53f0eb5039602480cf038e059ca369067008a020c9f5864f006201f4800858b28c6019404c80b7005603947818edd1dde109c2f783b107f2456c88381291d123b9c0a6c2b7128d03960158049019e071c833804500ca026405b811d0a7e03944a7833904b6439406286d51d6e1aa41888fb31e9a403a072c1c7008a026403280cf0a7e04740158049084e1aa434e86d521ca071c0b3946d20ce011404193eb0c9e518c9f4820d05a60ce47d440cf80ca071c02280bb0132419c05b9139019e00ac0a6824501d638147da8eff2016012408e833928f6109c072870c848b05340e38045017603ac801414d838e011404193eb006201f40b3946d200244e405b80990176193c2c5806528c6033c0a680eb204e3c3c709946b086204740248cb31c023b0424f90231e9a111c1b0414d8846033c0158065038e011404193eb0afa026483380b7227205e40a68247048a0e94785873b0e7a1ce436d86870eae03ac70e8dc3196e32e419c85ef22f204740a582710d5a32c2122c4230489091e0e39139016e419c022809901064fac2be8065019e0534024824101d6091a129d3992822492427e4247884600ac7fa8ef5023a1acc39485e8848b033c0648065038e011404193eb006201f40b3946d2002162c3278099016e0a9c90180eb128e3bd465a8eac84833c2c39b869f230e0834169414d81d63f2c7718df31f5e047402483a528ed033e83380dd069a00c40e3804501064fac03e816728da400406780eb01ba071c022808327d6162c0b3946d0c9e02ec042808100fa02dc89c80311d0a39f471985ef28d60ce490182b700f20d5420a840b1cce0e945b69205178d039610693e8819f03740758e7080cb419c03281c7008a020c9f5803100fa059ca3693e92272033c0b380c91ef208b4800858b0eb2053490140cf80ca419c06e8e73048e393a03cc167038e51b4022808327d6193c15b8ef880cb4fa403c8031038e011404193eb00fa059ca3690010afa02ec83380b7048208b403280e504a60914067838b01d63c5a1c5c1c72272011405d816728da0e4404193eb0b16193c03e9067006203ac7ef8339056e3be49f6838b082a3fd480f8313074a2db21c8c0eb204d033e03c8075093a033c35f873f07220d1c00d42539f8e3b941f783ab128903960328031038e011404193eb00fa059ca369001048201d4327857d0176419c12380e5093a179c1d583a728c23eb2072c031038e011404193eb00fa059ca369001048208b42c5864f20ce44e407282b71df20536191838a81cb091c12980eb1f4d0196833806504a6091c0a686a1270603947d346a1a0ce0d360758e54829b019412382530062071c022808327d601f40b3946d20020904116820d00f2162c327857d0176419c05b9139098a03747258e531c520adc9cc83ab28d63be41a383530716102c177814c80cb419c03280dd1cb101961068079048a03ac06e834d038e011404193eb006201f40b3946d2002162c327857d0176026405b91391d02369c72f83ab056e4e64a358ef9068e0d4c73d840b0d420194735434d9d0a4e0c7ef4241838e011404193eb20ce4e941a68241049a091c0758f7c84830fbc12080eb1f410fbe0758fca869b071c022808327d6162c0b3946d0c9e15f405d808500fa419c018834d07de037472482411cb10fbe8338253049a091c72293831eed0d3603c8075093a033c35f873f07220e3c1a3834d07564bfc8c783ef203209347ca4f799f263ee41268f789f2709041238f92928f40f49cc45e7928e033a095c12b093e422c2f34eeb893e4fe26d7c11d02523baa027c049009e36ba77cc0570c5e0d74a3544fb89f610fc9854dc59df20fe46e2501f9fea0fcc80f438b8b860e2a81ec053207a463c0855107884e00ac0258123018a468488380ab1db9096e19c825a8eb7118c3ad85e9884e091c2f785e8871b401c1c68ff0a8fb194425f909f0c5a4a22a3dd0030bde3ed253dc26504d629ea6f2c6330c6a317a026c04d0092013c6f25477869200ba944d2890035253e4a78ee4a5af012c96b53f993462b7c1648a94a2372a4c16489a0805f00bc218911aa407193c8d8c2a7058539b62418b889c53394c714853f1ca914ee17e853a8eb3015c4f0801a8717455411d414d829a02840558d98829b1a8422e87570eb21ce436d838b029a39846cf80651cd9463e3178fbf8912006a73acaf5134e0b2454d4da191e22464164892a93c30d747df440b881627846d083f91ce91a8635086a70e721d741c5845d1ce2) (ReplayFast.packedGroup 6 0x4a63348b170cd204a43258a7e825319a43338b1b02521bec58e41298cd204a426284d50cbe2c9a094c66902522c9c49781490c1e19d428a847a825319a43338b1b0cba24bc0948a2926c22c548fe8b1f0a2a485c3bf932c825319a4497866716362c7c1c581290a1e0c421c5c5a70b4247f44d98b210a2a36c495a932c862319a449781490cca2c8c3338b1b164a04a41ec8311088a0dec84e43118a8e1ebc81c41298cd22c7c29c8b15025211cc1bf836f199d04ae28786dc811f0c04942408d8ba641d203fc66720a500de2b485d10b961bf48e8403587ea338a019c3a91eb1004e1c88447006e1fb401a803300262014267863b0cae1ef43b08422802700d422380130816074c046807f006e00d42f4407f80fe1ef431887e9210e023a046c40b071a0a0401b8035088e1fb426a807f0f7a1d843df84d50c6200c46f7882128861faa01bc035088e18c4009840b011a127c262803703a601fc3de8761056a421c084862d26be04ac79b93c5117504ae3f4808fa66e219203fc38d20b60c4201bc033088e00d424f84c5100a4c1c4004035892e00d49ab883c806b111c00987ed09aa00cc01a86570f7a18c420580370ff61f940e99087266e218a01bc4470fda135401a86570f7a1d841c6840b233e01fc22b8037051e0a043f88827060600c49a088e2806f1fb4223801309aa00cc01a86570f7a1d848cf840b0f921ff479b803680ff111c00984d5006600d432b87c50f061ef43b0840b0a8214542f382b51e6e074c3e48402806f42e44044035a6ae135431c838b106d00c630786192695004e00988e50062131444f840b071a00cc40c828110521fcc181843310de19a4a1288b680630e340198013103200c4205828f011e00dc24f889f28be1e8a009c0370062004c03f849f0fda1a741bd9327006901fe262807f006b102c019838d006a00c43fd87e50502077440f817906064d7444b407f80fe13749a9840b006604ac3fb4403901242e43fe412b871a023c01b803100260a3ca2f837b04b501fe2629353071a102c1308033011a00dc018801309c61a1c08486a1051e0dec18887bd0f861d84346807f110e22d409585f480ff1314047807f006e00c479b86ad04b604ac68e85510a9a11dc20185f50a0e233a356d3c511191a8640088050fba1fe4347c47f0bdf0bf4334944c88170e3486b87ed0bde0e342058445011e01fc34788e5116e11e444f84d30f6a3d040a1910c8d1f49943f6838d088a023c03f84790f6a168c0a1869d0d1e151a34ec4d909aa221a347c7810f7e1dfc3b090cf0cae227446f88af0c26486a2f7c38d0816111401988190d3a1fb43fd90a12646136485c8345100220240a184810a8e1dfc3b0921b101d102e01b80310d1e17bc34e87ed09c61a84205888711a622322f7c5ef26ae20da2f7c037006217ba1c5c38b10a11a8685f83ae8d3b435c1c6468f806e00c444f85efa17e0ebc1c683ef81d20d12019c44700660fbc24bc4dd093d0fbe1f7935310810fbe205863b26a64d3441e40338066125c31d87ed0d1e0e3482d883c80670e3401a803300620fbc271840b01de17bc42081c3037621e419e8f4e87df4d4c41b883d24ce4d54422838b07de21421c5d355108a12041c58855245a2132343c0e924b10c4618886568bdf00c401a8d43071a31dc0db8d5f10820cf443c45e9892e231a2f3c037006644122c5c2fd289114fe1d48efc89fb0db42b1944a893f0e34019803102b603ba24ec2a928e11266289867088c7199c3e8445d8a2e457a1e7c5631d150e361c683cf098a4d4c22e8631109a1264231882d107a421c0bc87e10602502c9a74499a6a620dc426836d1079118e1c682f90cd24d4c1e784c51a3e20f222ec391088f4d4c42f4433a10e05e445b88e506da4a5c24a442d8602109e31a91dc884720149e28800879f4d4c1e7440b8816135c26888a4881722342658886879f102c2118525079d108e1c8885f062220dc420883d09a24d32205c033006241ca1f7d0cf0f7a1d8479b4391a0de18fc27092cd10250e3e0db8d28871b20c4847864b10610e2e01b8035071315a48e1434da0ba18a43eb43498c6646e219ac647280e3eac8d6859e862318ec42042b78c76232a138c0f90ee100ae28b802a848b0a34122425b8256362c405900484a73d240dd8d52848f0cf433b424582ae0d12120c5b30b35071e17d82fd120d053612e93f08257346c9e78d7c825304a458a8453164904a62278457165d047e1958f5081cb4cc420740cf82823eaa05dc905099901e6382821e80cb109c219842d2029001e0b381c7008a51b404193eb000e193c03e8031054e01dc00d4049a0ce02dc1a2402f9fe640241d290248057120ca2440099e622e7c2648b92800f059c0e3946d008a020c9f5864f0afa02ec04c807d20ce02dc89c80312002162c0329463019e131406e947d000e00bc1d580090056012472681291c5501261d58f0b04821ce46cd8d990eae14fc231402b9b4e0904735400988460eac004849d071e1ce43ab802b08ba3714231845d1db60fe46dd402f8c9e15f404c80791c623bcc6e08f13093a0d241d38049086204ac01788171e2236bc1298e8c80f301f4262947d0c9e15f404c802b00f24f94072849d27ba1afc39f811f08624244700411f9fe20e9c1c640e58afa3a046d18e6500920e9ca3b811f0236))) (q (q (ReplayFast.packedGroup 6 0x152c91b43f585fa25521afc10705f210a216dd35b1be105ce2d4837f2866041c0b983bf09820fd41b78eaf06be12041b785c101f2257c12782da87eb50cc0838beb163e30145ff848105ba5144a3c807f098a2f7c28a912285bb0bf44ae41738b520dfca19817306de041c16e835f96362fb41a482fd12b10b761b78eaf09020fd427a80f905ba257c127c1070ac643ac1a4824f0f0d0b761b7895f05b7041c173893e849f041c16d82d90d0a3f4c31c831d156d05ce2d4810717d62c7c6028bff02e6257417e94790e0e2f7a0b9cc0308e62fd422984d5202e3b0c86784e70f8a1e0c8af405ba866093c1df84c105ba498c1f3835f0236016c5de8b15177212043588a4b05f605ca22ecb6d0787455c5524173a4f201fa08dc63f0c5e474485985a502e5016e00992630c7e015c1df9433020e046c5e68b1717ae0f0c3588a4d216647f428a805b16de4cc487685ad04c60a345e7834508a6050c2a2405b97ae041c8d3807f24fe120c5e7805b1795046ea19810702362c6c5f58bed25b243ac3c286b10b6a294208dc3bf08ba046c1b7906f098a42ac88780f90eca1e34875895e823750cc60186b114aa046c2b88b768adb1314a26445d963e2c841b790eb0f1e1d9c53f91b3221d0b7612784c105ba2f2458a8bb908ba18e45e18aa50ad2470c9b4819f0b6511761fb82fb0d62292a1fbc1070ad90b7612784c105ba4da42d980130ad213048e1819f0c8e015c7d5843f0cee0fdca0f43fb8026191c7d589050cee4ceca0f42dd849e130416e8beb179a2fcc5f692d9289e18e45ed93910e0e2fa216ed433020e0b7458b8bd117a610a41e1c2fb0ce2174452642dd88ba16a41bf9433020e120416e8b25182230246018c1b0c72158c7578f8b05c243a216ec48108ba16a41df837f2866041c24f836f1d5e3e2c2e082dd0f420f0c5fb87b1243201fc3a784c507f517061b78b27164213d4a2790eb16321e3c32492bb0971127e358849e88bb170433843c185922a9c3a289ce849f093c1e086b1044a2ef458a8bb91496120417d906f098a2ee4a19838d820e3ac2112cf650d62041c1c68f65286611742f48b1717ae293417d822516de18fc2f5cfb1154d08967b28bd3020e09a48d3866d06920fe4382822502f23d7c2e545e986de041c83784c5221e1d943b1878d21d62c8452b85b585f61f422bfc2fb05f228e222ec63f28662c7c52a8c0305f6041c3d887830cbe42dc02e84c517be11745fa45718c7e112e7d88aae84c7004c999828d2811046e5ff82fb020e469c229868b0f4e19b439784550896120444c889504c642cc8fe83050a2a4ce410e858b023643d21e0c24f1eca041c35883c117922c545dc8a4b17860bec31c856da19650542658bbf0e0e2eea1e0c6b11eca0dfc083838d2866041c2d4849f07822c5c5e98a4d05f610a63a8878d1be205e40828aa687ef091499843c18b6a041c240836f1f160fd47578feb078213d417085cb1ff215842b7824d21d24c347f2857f07ee10a227ac36f164e2c8431c9391289e2c742928b18893f041c58f8bd114aa30145ff82fb0c7251e4a0a849797be1c1c5fa42e785f20d22127c2e72166093a1e1c1070691093e1738643020e1ac41278bc9162a2ee45258bc30c720bec865941509962efc0718bba849f0b9c3588643020e093c1c6cb1b17d62f345f68a5125b20bec1a4424f8c861bf41bf9433020e16a41c6824f162e2f4c52682fb0ea21e346d88df1139e05e40ed938f2635093e37e85b506de3f4c7f583f51eba0f041e1824f0cee3fe43248e0f1fca16049ff83f7a44a17aa1c6c107163e2f4452a8c0517fe0bec31c9479282a2f7c0718bf485cf0b9c31f86b126e10b9e1fb825d060a078ca19810705ce1ac410181750ada0e3458d8beb179a2fb417e8496871b0974101857102ea0dfc2d4937523a618dc325867307ea0e34553449786de0d22173c107177a2c5407c82fd05cd0fde12e837f0ce217449ba90610ce625644aa895d12a60dbc1fa438d89020dbc1c643f59fee3fac2738eae871b2f7c60284cb2695041e083838d216504a628783dd1e664dcc283410787ea19940838c0f02524cac8ef83d18c921bea094c665020e2f543328031181d041e1fa81290cca19a4333849f092e14b429884e3099a17a428784f509e60dfc9258cbf19aa334406c834b1976031409181070d961d2c9b283d119ae0fdc9898cb88bd3127c1fa84970a5a13342f4468797b24b6c60245e99b9e127c27185e90c8e0e3433b45e98b5233622f3c0131f7e4d1400d45478c461bea24fc3f50a42125e1c6867a8467004c119443380264b821c6c12906460e342198a8e88f74a8c753443382520c8c1fa8433288247f428a8aad20de131430c8aa71236124485e932c888f004c0c492c90ade463a219c1290646004c09482a9056a05e43e086650cd62acc55b82c9133a2a9c9648aaf0ade4a2c9ae84cb15510f8e1f1925288471b9c17b440b89fe170a201c56f26b10fd63338129237a2aaa1c6c1290cca199c1c683f50a42149c2018bee87eb04a41fa86c324b2189c097909487eb0e34094852f07ea100e009831924be1b0c9ca92590c4e39440ff947087eb0e342968515025219943078bf907ea303c921882308f50fd69d0812887231734300438d82520c6433d41298cd204a4580838ba2ae29fa188c5210ab1) (ReplayFast.packedGroup 6 0x3eac28a944912a50b865e48bc30c720be41fb40fb8f1603ec38d83bf05c6078c37641eb802207ac09682e10c8e3eac3219157063e089455591570b822a9a112c5cd0ad2489c7a184c1044a0f9a170c12d05c211568ab8aa685c3455c55b915715620dbc31c944f27222ab416fc7071551089600c922083d707aca198107044a2fac5e68bf316e60be43e88763280a2f6c96c81070e0e2fa426a85e2844b07ac008943305be08941708bd511162f645b783c50aca0be465781e7149a0d7c2ea8bd310b2168c94342e185c23eac28a85b9227e2dea170c36f28660b845bf8b7b16f248e4225d2690e0e3cc2170c2f909020dbc083844b078a159489f8f990a2a1e1c3c686750ede1e5c31b92710b7a0b84310444b820e46e460343c7878a1f52112c2df03d60044a198107044a2dbc17c866d0e3e0d7c5e98fab244e190c9c28515077e0c140f1807f0c3e0b8a112c011044a0dc63238569244e190c2b684c105b2168c9cc422585be0dbc1128b7f16f218e4a278b7127221c1c5ba422583d650cc11242e9802617342ff83911e1248dc2e18d830c4619da112c2f906de041c3e892190f0a3d5c875861118164e44265822517ed0b7e0f580112866041c5e88c0516ee120417c82df18020f1492890550a2a3eac5ff86390ace413c8da42df980a0be424085cd04220b7c5ff8fab244e190c28a83bf060a13a47e787ba85bf18e416f4211980a462410842df85f2041c34587bd05bb041c32b94150423132c24b41eb963e2c9c1c58b1b162e0dbc07f8571243103fe9e98b00806f0a9c16c862e802300dc0088bbd162a50cc0838bb9090247f428a858b12a500de01b801103d603fc5e68bef0aca41bc262909a81ff07ac01b801101fe50cc10882dd01fa041c3e5876f24f603e44aa42dd802207ac10880fd006e0fd407f426da4fe2f3a108c1eb006e004407f8bd5243e1204108810709b63aaa108c2fd12c107ae01b801101fe50cc5e88c0105ba2fac24081e9a4f241520b9cb77025b455c55740ff96462c7c58b8b1b01fb49e489f4011806e50cc083812d177a2f2458a8bc7178a2ee45e081730ea21e543ce801116da02b45e1864701c33ec455240ada53615942ed86390b0a03849304011820e05cc3e59127002202b407e85b707ee185417440fd82e6041c55287510d1a08442f98a4b04d61d144e640ad80220f1c08381730f621e0c3e591271d1e0dcc1b38883110203e407e80ff09ce0fdc30a863b177602b42db85df0e0e0b8c95b84d5218a404c2a040ad8ea21a3468885f10be607ac0f480ad21ed0046083848102e61f2c3b787510f3a3a3c1b983671106220497386b70d4a13a42ee85df03d603f407f82df07ee12bc008863b04da1de46a6851b28b104b601b812d162e041ca198bcd11122f545eb888517a20f142258bd30c8e0dc42f58b6e86e30f1417c87cb1d1e43fc7e0876f224e0d941b881eb03d2177422a84af24a213b430f8515285a0b92257c0fd01fe43da22ac45504da3532225cbd70bb60fd47e0412da86600dc1bf812d095e112c1b7864709662fbc74782f916e63ec455544b3a86600dc1bf812d095e112c2dc84b30b83191c2e092cd227d17063238fb1156516e6240836f2866041c17c87511d561e34262836f1f32303c8e091df0a4a0b24559903f13b112ce5bd9275227d112e60084b308962dda2dac18d05021aac0f0444b8c8e112a259cbeb09020be493a9054895f2c8c58f8b1b164e12042b89230825b16a425784b306de04b46068c111812513c91c8be50e0e46fa096c36f025a2fb45f785db1ff104b61b7812d180e3a3c17e895e825b0dbc09690ea89d70be474744b397d630046018bff0902176c2b385b901f22572257cb23163e2c6c5928b21078a0dbc2ed87d4894b1d7c3b7927909d5043e33a86770282043a127d275043900de0868036844b1c1c5f0412d8f1e1d9c02dc481092500de02d86250c5218b412782d9025a47f404f936d0c863d9401b85d1206e01dc25984411fc504b6127822502590cd66d88a4a844b016c16c862927aa016c12782d9044a1ac483790b323fa40dc25292a8849f016c31686290c4a093c2b682d926da167c7d58077095e0cd22b8cb17260a132c3838b188adb4da496a84c126d9093e02d862d2866041c1278b1517822f0c0b98570849f016ca19856d049e2f445e983f50c5a041c2b8c7510f1a127e6c38df0849f016c314824f0cde170c16cc62509f619d2127c05b0b5215b423e837f2866127c1b78eaf049e0b6417d8fd30ae20c7433885d1143515c6358857e849f3abc2b88107049e302c75584cb09aa2f8477d8bf68ae3041c2b8834916f115c608382e717da03e44af424f849e3aba2b6cb1f162e2c9c590836f0c72513c9c88b190e0e2c72096cb1517722ef4240943302e62f045e181070ea21e346f881790ada4bb202dc12d00b6046428944f5820e46e2217cb1b164243ac1fdc78f0ece136c887412d80b619bc09686470ad24ef404f862f0cee13048bb93992386067c0e683fb0a2504b6a198107025a2c545e08bc302e61d443c68df126b62a920b9c2fd12a504b62d4805b2866041c0b98bcd162e2f445ec8bd309ea0efc26083f528a20d243e5876f224e144c4aa853901f213bc2768eb50c3e10bc399812d05c913d65e6866f020e0fd41a4851312aa03e475e83f31d86)) (q (ReplayFast.packedGroup 6 0x41c86544ab80220164047803686bf041c1af93c10b150d7e08387d10b161efc28a90cf1f562ac2047c0131e8e0a242e991670dee055c9889330806f50cc0838037179a2c5c5e88b6f07ea2554047835f17a5023e3e5912701f23eac3218515060a49bc04744a3820e1f4486287bf0a2a433c7d58bd281c346245fa4037882600dc070449f84160b7e12e8676806f50cc0838211006e2fcc5b98be912b213540a487d1218a1efc28a90cf1f562fb201bc211286600dc266864909020b7c2668215098a120408384d512b6512428a92671f56482201bc211006d125e009828b050a16bc7d58643244e4e1421f911088bb174c17484010bfd104e02c940f00210dc638c907c80bb15a4994405986e21154a19805906e2104c24b863f285e2aac31f805d216e120422e891a892f2c6c2408a29020e41bc262892f091f0c0ca264413a866004402c83710826175c8208107091e25645f482fd0f621d9c85b8def17b5123e2eb90412866120421790b722ae1176083858b155a112e28b8aa8885f455c48d44138bae410458e8b1b090224bc083906f098a42dc58c944d0227145c79b8df70ebe044c941440385020fba1b8c05906e22f5c5b78011162e0fd45e6943307f629345b781070d161cac8598305267241bc270895502922f3a1fdc3f5020e175c338851112aa1ec45e786d127950dc602c943306e20fec5f58b731556431c26289591d721dfc8fe8515265a105c5f4407980f220ca1fdc4810422041c1fd927928910fee08382110f621d9c240807f12350f065bb895d17ea03e483784c509be1df428b8bde86e32c6c580810727a61ec43b3848114fe01fe94a90c680b3016403f8454849f1e1430d857680ff016403f80ada2ae2ada03fd4330022016403f824f071602b48ab8ab4815b02b416ed157155502b616e80ad05b3192ca1740ad85ba041c3a8879d0f2a0cbc50d82d90b9e2acc94d80ad02f22ac43238677056a0c14150882485bb041c2eb915705b3120416e424f80b20e2c110d15703d70bf448d407f825a0166008805917ae2dbc58b82f917a22a9c03f821d17a901fe0838bd105f22a9ca1987510b9e01fc526935b061a1e343cf857703c615842e2407f87822f6202cc011286601fc07081eb17d62fc45f98b7317de2aac17c81070ea23a3c186868d06c6093c528826903ce40e411090ff088a01641df8414849f1d1416489d283d750cc03f80e1049e07ac1088c0f253605e40828ab683d70384108943303d60b62171c68d268617ca16cc10708963aea0f5d43300fe038412782f903d6303494d8179020a2ad20f5c0e105f250cc008807f049e041c0f58ebb043a470438391de843b4d6c94d41eb85f2041c3a8830d07e22acc41a81eb1d1e2ac41b9864705b217742ef82e30bae19dc7d58a1b060a145413481e7044251642ce821c85c7120408382dda082499c75842d9820e1d4434687ab0be6517450d424f98062ddc07f8c0083d3079c3cf40ff820e0be434587bd01fe301455785db05ba2ffc31d82c917be2e544eb40ff820e0be455787510d1a1eac2f98a5504d61d144eb40e1a86603fa03fd43301c203fc03f8bf316e60be455581070ea207a43c6861106e107a6083941521962fa438392f480ff1204a19801101c203fc2e7810705b2192c10887510cda1e3438f81e9049e302c2b4809f0b8a0efc0f1807f0a2a19f418282e30c3a0dc642b8104849f1204a198371020e3aec26a8bf7049e03e44ad43718026447c32585cf0a22154c7fe867506520cac28a846d00fe0efc1bd841283d3041c07f82d9042207a216fc1070cea14542c5896285b312042e781eb04222ac404f83bf24ea01fa108c2f905fa24fa0f5c107151e2adc17c8639282a432c55684cb05bd03fe0838b1b164e12042b880ff1d6103865f58b1f16ee0be4108803789020e32008c1eb0c7e00dc070803708aa07ac008803705b218fc0968fb1155618fc8fb80fd13b22acc863831d098a459c94c817d14b10b6631f85cd1e1219dc8fe8321063e0b8406486b101f6144a01bc1eb0c7e0044a198037162a2f045b68aa505b247cc5e142db9b6205f4132807980f21e4216cc2f9020e07a63e8878505b503ee0098ed90d76471a064c25d040e0b649b8403783d60044a198037179a2f440648bd5162e2dbc07d8483216e2f2a07dc2f903d1032658b8b6f05f218fc0838371271a19dc8fe8bd30b4e0c140a082e103c60974751832d0192187c35a40c9a3fa145431f8677060a03ec1508615218e131416280c909562f2c251876d0f12127a07dc2f9020e1ad201bc1eb002250cc07d803707f6100c1b78bef09d62dca201c36f020e120407e8b7b05f2100c60392230cb5100e17c84f487f72c6c07e8b22806f0dbc31f85cd06e219dc8fe830502820b840f1825d065a10bc01b87870f1e0fec893876716e60be417190c70c3e131424740379eae158401b85c281f72fac58f8b7709020be407d8fab06e2145482a8c0081f72c7c5bb82f917d6120407d83f783d2300207dcbff17d64e348fe85a705c2078c75180fb0c7a0f9e85b8bde81f747f428a863f0cee0c142e68b1f16ee0be42408107155e0f9c07d82e30ac21c742e18777258d0f9e28a84810542431c26282c5019212ac5ef84a3257e1db2170c6ed08063bb20f5d43303d62ee422e8bbd09022c5408382f905c2) (q (ReplayFast.packedGroup 6 0x2b629086fb0a8e19ec312864b1dda0a7c9af4027802203fc05680270a1e41c416c8aa6804f02b45eb8bd101fe01641fa801109ca50cc0838b6f0bd21f443c2811b17aa3e6494d80270b3a469c0f3837521fd046e08383dd0b9e027c5e9834906c6427408d93fb02120f52056c011015a03fca20850f20e201640e383d92866041c009906f21da051c262863f1d62006c980847d02d60ad208dc5cf07ba143c20d909c816b427405a86ee81ff02b402c94330bd203fc5dc8bcf24fe07ac28a906f098a15043bf933712a903fe2f480ff015a016400881eb0a2a14b42f5906f098a0f0c28a836f242e1db422a8be508fe47649188765181a1e347ab90eb0ac21284604838123a217c408d4455a42e1dfc3b6836f0a2a18fc255845517ba1d9423f878d24623d5c8758bf90ac212845fb83810b4a42cc8e893990be313ec9b645eba866300c5e08bf517be114c26385410efe4cdc4ae45e9823202b2172c1090a0d03fe0568059002250cc08380ff05ca2f5c5e38b7d05f251045fd87d10ec64acc94042e581fe02b402c80112866041c0f585150a4214b4172868b0efe17a45dc8bcf09b6457a2f4c107286600440f5852101fe0164056852d05ca1f443b185e916da2dd48b691d916e117a602c80ad01fe00440f585210a5a1454a1984db020e0b943e887630d161dfc22a85e3977e154e996895288ab47648af8bdc85cb0be45b78b6d16ea45b425541eba3fa02b20b9d2b71d1e2fe207fc0ad00b20044a19810717a2300c5e08b7705f21a2c3bf91fd0a2a14842968bf517be131c8af40ad80b20044a1980ff02e602b45ec810716fe0be40f58bfd0fa21d8c172852d1bde2f9a172cbfd09da2f6455b864b05f2041c3e591270fa21d8c287845517ce451c078867d060a0b9430f849088ab041c1528bd883d700dc55b417381fe016400894330aa605cc0f5852d099a0884275845483d7143c0f584c5089213320f5cf8d03d613ac55345bda6c2294a0b9c55300220164a19810709da05cc296821109d64b8c5e541738aa6004407f817300b112be9ad935c82e705cc8c084cc82e705cc7e184ae8aa7004407f85211e7e154c2de85c182b64cba2dec0131f7a11942dcd3310cf5154e008855309e916769b08a4c8aa700442a984cb0df6192c3248aa88aa7004402c80ff02e6041c86586370df505ce9b0857e81ff05cc22a837f0022154c23980ff179230443438bfd08a616742768fec8b3b4edc27145858b663fba07fc55302e603fc00884ed07f60f0a2a9c01102e6146c26285211f1a03fca1985530ae22f2434381071d561f4430d87851ead15c608387d121961e142b8451b8a1a148428d45718c223d5c5524553802205cc07f805905fa258c2a984cb0e0e255a2a9c5211f1a2a941fdc36f07f6023a0b9c059002250cc083817317ae2ee45b782f909ea2f3c22984ed21860ce46a6451b8df650fc31291ce89eb00dc553417381fe05cc1e884f5178e30445fd91bf082513d602c82f9002250cc08384f517922ff4229896309da034227ad43309d613b626284cd2416499a275c1072196184c75843d196da2dfc934837988262dd20b9c0ff00b20044a19810702e62f1c6088b7d05f21f443b1940507a22f920b9c01101fe0164a19817306f200442908059020e1a1c5bf82e71f56302a1c5cf99181d0de601b81070fa21d8c5529405276e2aa20b9c50d0a420be42bf8b6d16fe19c41b785d116f63e643c3878f0f2e1d9ca028fab16e22de46ad837881ff04b45bb801102e62f4402c943307162fd460182f9180a041ca0a80ff0c763004a158bde87170e2c0084173a86600445e881731782300c083838b17ea038422980d112b90e2e01b8aae80b30e2c02c44e9838634ea255c36f19f61dfc93c915e80b3016400894331602510453f90c7098a4f4c0838b1d0d161dfc8fe8515265a24ba252c5d32171112e153942088270dbc9c883fb8c22184c41c857480b30e2c02c435f88a63fb2047d2171e0d01665808b27162e0044a19810714fe00dc58e930527a6502ca0a40378c961bea008c3fb0022016401b835f0c7e04b4047831d22ce50ba047caab21da1684558940f0c7e47dc4ce891b155a42dc0478aa91436212494e8db087f70e2c1afc03700220164a19835f179a2c5c5e88b6f0026174c4458adb17a60fd408391fb139e0fec8418a4c8783145c3be435f882600dc008805923f60d7c108844b218e13141e08beb16e625645f489d302921294528826524f91296009888f020a05e40c5929b09562fba1e0c211286612041e084a516ea24fc85b8b7110921dcc3b1807e894b35842d090c7098a12945fb895f01f21df485b851717c1129627480f90902129403f44e9a3f6041c47b84e92106241a274c0130fce04140bc818b25362584255d11f0035112e5558a8f123603e4556906f098a137c225877c86bf2c6c5808b1d125e120453f90c7098a01fc3b0877f05bb49e499640378026004402c85d32866041c01b82dd179a2c5c44583f5281e2f3c3d8877712aa21245e5821509550b760098037002201642e982dd06be133410a84e909aa228425544e980260d7c26682150ba6224c255c0e5085f11bc149860286bf1314235851122690b7601b82dd286600dc255838b05b22adc0e3842f09020d7a273c1e31dd912ce313862b055619dc81b8eec895f) (ReplayFast.packedGroup 6 0x459452d85d723d607f41c68c0e838f05cc103802700220ab410881c6855b009c008830100fe246a0b9c027002201fc55740e1840e50cc07083d12866081c070847306fe009c008810702e630445e4868712c62ff42298d9d0b0a4cd452d417382e6084603f926681c303841af42078e0e009a0b9c17307f60c044a941c7a5464d720b9c57100ff0ab419187de80db08cc3794027a866041c013806d099a01fc287837502e62dfc4b18bfd17e60c049bc81490efe150a0b9d30706e901b601380112866041c286851100da071c5b8895717760844180836f02e646e45f041c7804e1444008850d00da50cc08381c7040e2dfc343896306020d240b98c0a80db50cc6028b7717be25745f58301056e118a013d43300da1334013837597ce0dd45b8402780da1334a19810708fe0ee45bf802712c50ee6a1983b9020e0adc3e89071053d0f565ef895d08fe009a1dcc06d00ff138c266943300fe0d7c1e881c706eb255c18084ea86bf041c6018b7717ea25745e081490602086a03fc47306fe30445e4868706be2ff2036c011286601b403f86dd06ea2dc44ab8be306020e36951929a86eb1b74009847f020e1f04838829f0fa21a2c336872b0e0a0adc6088b7f181e296c7f091651816050c3238c751d6213142ac855f0a5211b215bc47f09961ee214fd3d1127e0c0c51c42218a421f5a03fc06d286601fc103821196e2255c5dd8be3060247d2103d433040e071e26581c6840f50cc5bf8687181e258c1808e8e838f11fc31d87b9011e041c5b6944712a501fe036807f0a3613140e38be707f62eea0e3c07f0a361314036943308fe19c42e881c680ff01b4008943302e619c42e8820704222f6c5b88bbb06de01fa108c47f0996071a103d43317e62dfc3438c0b27a20ee20e3c1c717922db49e884ea838f041c1b78eab27a20fec5bf407f8ce20044a1981730ba22f8403f8a4e82e70aa432389050ad250849b4859f0b660724843407f85fe0ee2036d433020e30145bb8bdf00b311fc265895d004f1ee4a2340118022009c03680590c7e50e48ab93b1002618fc999808102ae481202cc01300fe2f444458059042201b40139433020e05cc3378adb08522f4a0b9c07f17a20164108806d004e50cc08391fb139e43b43e885a10f0a2f4c6d881c680ff00449db8011040e143c15b8059042201b40139433216208841f3943300220164013806d04220adc103850d0a1e42c41108173098e11fc0369433020e1ec4755876706de01fc55242218026143c286866f042218fca1c81071e1219dc8fe85150a6213c427983750dda170c9b885610e46180c222822116e246bc4ab4221898e0e3484d8b6c840f004410382b700b20844013801100da50cc110944123f605cc1ea90b1053e2dc45f189d117c20b6c9b08a4e87ab50cc0088059004e01b410882b7044251040b991fb21620f541f3cbbb23ea2f8a1f1d23116f50f56263847f2866041c3e88eab0f0a0dbc4ee8c171b6243bc5254173802647ec5ba889317f205cc2e98adb17ee275416d85bc878714849af907f0a0d088600982b700b2009c008806d0b9a3c249c680ad025a2b6c2d38375042250cc08390ef04410e36263847f020e0344755836f12a50dd65ee8bbf256e2fdc875878f155a1d9c86384c523b10ade03683e700da0044a19805928822fd414fc211020e0a92110c2210fa21e143b183d51b6227748754221820e292c8848a4e840f14b47d5837480db004401384a500d904b600985d31e120f74a0b83e301fe50ec0fb8723216a494a07fc5d307ba505c82e82070c460b7a036c02700b20044a19806d01fe255417e82210026222c290812c84434edc5ec81071796133497141c78ce2175452640ff97b22dbc17c895509ea2f3c0a484ed094501b600893b7038e01b407f80592866133414f8221056e2f245f392c1181d0ade08387d10ae21efc18e864307850a7e0838c0512ba0adc5ef41c7802603fc01380110a423cfc096c5c108e211a42dc406d81fe0dfc0138059002250cc2e68f0922ae4edc1f1829f099a138c096838d038e01b42b88bc90d0e296c4b1805f1bf901b68a4806d0166180a1c6c0131e121b8c94987d924090a7e0098f090a4219ec2e084712661046e15086270dae209207fc059002250cc08d829f071a084407f852d1f56041ca1987d10f7e0fd4a1986871d1e303a1fac4ed0787433c5e1841317ed03fe08382110d161dfc3e887630f0a1efc26680ff07ea159486783d51f5614541e181ea88370dbc2a992b683d707ac5b643c39eae178a1c6d43300220164013811b053e3c249db84cd07c64edc2e68107071a15fc1e187d087c7004c04a808501260f8a1e1c76307860fd65e48be725662ff21e1c7630f7e433c1e1864b089601741eacbc317ee4acc5f043c3954a2ab49598aa8871b1734877838d0cf648dc33a84f928d207dc0a292930c06125c2ff438d802643bc78485cd0a5e14c42798723244e0ba430185af031a50d214fc107180a2ddc5fa80e105f20a7c5ef852d1f562ffc1c0c63928290a7e23f82f90719046e0138059002250cc290850d015a3eac1ba90ef02360a7a1bac6491bba112208dc03702350a7e2bf850d0a4230045ff8a550ace079c65783bf0e4e1bea08dc57f020e1f443b1811a83d750145b8411b956e2a94a028aa881ff2f14607940517c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c179411781f2045a170c7751e69032606482e081cb191c07243e38f0e1e5c2dd43d5848a004a1bcc0f90906494219ac44720990ba632384a10c5d0b76859827582824954196426384ea0a0c04b4255a6d6156a112c533012d00d601a90e107e60fe46734173863a011c21440fd8a5219e2072c90504c501fe26792e280b718a43168f2c804f085407240118022009c02cc31924be0aa424e914f056a4e5492c822702d209540a88157025e006c10283e50955009e02d84c520de50cc008802700b22f4402d80fd099a01fc55340fd96de2f6408382a9281e2ee44aa83010f621ddc27a8bcd02e62f5407e928682e70f1487f81e305ee1c1c07886b9179503f6a078bb91116041c99a9087149a05e4658823309cd016e02c8b6f00b60044a198bcf020e25541808149218a14548e28aa680b7046402d40e38ac6017c956405b80b200445b78bd900b61ef4a1981070d160c044aa405ba19e2a9c9728bd280b3038c26d8059004e50cc08380fd0bc2143c5b984811d62016407e802701c600442f0850f16e6016c49f82a50c7e31d45ba8873053e044c5b8821502e6025a07ec05916ee041c5b6836f01fa0a7c68f40fd80b22db4008802700b62ddc1128b7101fa11fc1f140e380b2016c9348b7f16ee009c008837916da174c338850f16e6120475f90cf16f24b94547405980b2136c071417388de174c3e082e90c05038e02d802700b205cc07142078a6e47f20b9c0110bc2143c859832312360c04a19810726f21f443bf876305ba3cdc5f440e380b6009c02c91fb2866041c1ea8207044a0a7c3e8878507ee038c2968fab1a3e0dbc4ee8335182d038e083868b0efe038c16e817287ef4edc2898dce82e705cc5df4207a8662f044ae8301040e144c5f58dcf09020fda103c0110a5a081a1eac05b00b218fc01380112866041c1ea84ff0fa21e143b1865d210e50342d0817906de37c460b44ff853e0c0407e895712a64b044b043d5a866041c1ea401380264cca27cc013231d13b60098fbe89d7004c94444e580261d62257c013218112ae00992528523004c14844a38026472a250c0132251125e00992d288db004c78240e580260392231c01327d9115600993088893004c9bd4277802609da214c0132661106e009919487ff004c795431580260c521fec01326010fd6009846c87cf004c97443d1802648121dcc01325910e2e0098f7a86eb004c8b7430f80260c3a1afc0130e610ba60098722855b004c28c424f8026360a108c013214507ae0099062812f004c04b401b8026006a02cc05900b607ac108801083d707ac01385d30ce2143ca198107049e258c5f983011d75093e008802700b601640f59433055a0a7c08387d10d161efc3bf90cf049e1454174932d12364b944af42e9955a4b945fb42ad80221f04a198107055a0c0434580130ba6192463a82150f7a433c1278535012e1c8c85a42ad8ba619c428791bd123507ae02d801103d64f9c93341eb80b6016401380112866041c0f58225053e1f44336868b0f7e1b4c3bf82ad14b62ff45e4868712c6472408b921d24324cb41df80f108fa3d4c5f942ad8c92433c12785150a5a106c90c93e51555093e7d591c51561089687793b70a2507ae0089433020e2fd44ae830102924b2c10340fd8de607f431586230dda0bdc27f867480b3016c2668011286601645f3895706020d7a02cc059004e174c338850f00b61334a19810701fa2ff44b18bf302920c048e640fd80b61334983405980b2016c2668011286603f40f5835f17cd07ae083847f243a0d7c5e440fd86020ab44b14059980a2f7ca19810700b1016e08c805a81c7254c07e895880b7009c008805b16ee2dfca078b6d06de1c1c5b881eb289e1d7c5bc876f0c8e3eac3218c750df614541918b731e7208945bd405b849e009c008943301c6503c02d89630d0e2f9c23f8493281e2f243b2875f0f1a0c343a6876f06ea19bc2868bf30716296c02f83ff07fa218422283bf078a276c60782e9210e0e360e9860287172fcc1c581fd1efe0b8433a43758f1a373c3cd8c0e80b7503c0718107055a1f441af8763056e2eec1b783750a1a016c5ed4375a81e2eec6e791df254647c21afc1070d161f443de82b7219e2f849728aa8855b0c044ab8953099618ec047424f804e25741808c05002250cc08380e317be0adc3e840e380260aa432482150a4a038c26e8c75064e4ba439881590ab9081e8e28aae804f0044a198107004e2f5c5e88b6f040e2f3c4aa830102920ab4127927f1772041c180866d0e0a1a2c395814922ca41bc52684c509be4d848628bcb0a2e2f32156caa706462f645538cc7099a12ba103c027002213d48de8aa681c30aa431f924c804f50cc013820716ee2df40708b75127e041c83784c509be12ac5b88b6d08fe3ac414f811326c22dca127d2790a89081e01380112866041c103906f210e13140bc824f0022009c843817921da41bc26f84c5040e0aa40709433020e256c4ab847f1bde3ac43b2829f0f1a4cf441985ad11222582127c301288e093c75842a585520c9c6f49112840f038401390b712ba0c045fa9433020e0a945ef40fd81fa25820e3c56f251505ce5fc80fd17d1038608c802781c2009c008807f151d03860b980e1040e0044a198107038e258c5fe830126f21cac1808107182219b438281490552) (ReplayFast.packedGroup 6 0x1ba408d87c1055213fc2199087003215ac0bc87910be220cc825878f0c2618dc31d876709f212448de8ac28dd3046c99a86e91bf61d6c3f3c0110fcb4e1c309922c8fc31f8451e82fb16091f8617f82f914551f7e26b80108fbb24641818a188fab29f417e89188fa744cc58347c392de4f144bc47af947a0c0c4a147ab8f5625041818a3a8f570bfc18089088f231e44522830312991e4617f8301122119f633e8b0305fa2502374c6e916220bf44a6473d8c4a016a374c30105f224e233ec30105f224c218ec965011e25ba08dc11b0e8a1ba439c867d0bae410499a831c8e734cf499a818d0502452c8aa814d03b21c8e073833e8dd3046c99e8627266a1ba41408677068a0534a0d881c8dd3046c33e93350e8a1ba4383831d80221ab43d787ab06391ba608d867d266a1d1437487c30e711ba608d8745267a189c99a858500221f545a887dc8cfb168c33e46b38fae432a033c5d700ce4e722cdc3610c4a166a202cff7201a0ea46c941438c9a18ac0a183fc846f168c11b858f039e0d8420283ae8b0b18b4359935e89a3078473180af1039046e26882a70c9e067c08d85a321a21612268c11b09a21b0e2d1882f051e1ed4156920e89a3046c2d184d10f820aa4219856b0552191c03b879089a3046c2d186471f56516c2bf870709a10ab67d5831f055a1812352c36d157118561b6836b165114cea2d857e89a31c7432185a328b6011c196859910b2020c71085d32355046e08d86c323de1a94153819f21a214cc7dd90cb0e4e18c400891df25e613446204533a3de1a94153864f033e0b0418290d10c621f2c8938c572196185431d8a6b16924c6464243d58a660f52361c11b0dd21c8c39e908702f21f4c32b86c30f791f4e3938759a536477a39ec11b0dd21c8c35290cb0022135c56747398e46315c865866500623192374c707023613fc352873d06391b0e318868b1d521ce218ec6310fa2432c3b1861309222b3a0a1c3970b3d046e323811b033e050c37482a705820c7419183050eb24d6c3614759802218c426884d71e6229748ef86fb189630ec13493f707623532374c14302360a9c323819f05820c8c18282c5002214bc31887af0d86432c3e881790c2618ec3b180dd0922076461c8c3f04c224b2361c63126ba150c86586150c762d1c534882518f514be32984cc82872e5408dc6470ca61ba43ac882f0d86039412284cd0efa004c2b583950cea167c2ca85150a5e07240e68b51056a0d140a1811a8eb3191c3ac87c105521e2c2199087003215ac84c84f902151d6637480110fa61d643eb87dd8c62432c3e8863b0f0a0a8c56b8f9b15851f5e00887d589a2135c56147d38dd21f0e0088ad50f851ba627f86e9105e1f2610a83d489ff1f0427f46e98c8e1ba400886ad0f871eac3d7c6690c1e19942a18657234a2cf23d5c6312196184c3d587af245a2b1c549917f123d046e31888c1150e288408d8ae88f770aa403447af95d2249c8bf8a9e8f572b94492917f15351e867cf91711ee51e6e9bc8ac88f2b4de45c3435f864e0c941af47918c8e16523c5c3271bd23a5a3bcd0cb0c261de23c0ce6d170d1df61fe84328ef30ad40bc935d289a2b22346c68d11e60c0c4c54775881e14cc21447738ee624dc1818a2e8ee70bec17e890e8ee32984181896a8eb71d6c49b830116191db63b6893b05f6244a3b6c2fd060628d23abc5d70ead1d6e17c82fd12911d6633282a287ab19241ea4757831a0a0499a933d1cc608e23a9c15b1ece1d3e8cd813d01dd1d364d68aa08e7f10ec7d5473d95d61354567473b8cca109a39cc66519491cde56584cb15b11cce4b593c512ed1cc60a493c68e532b242658ad68e4f31742658c7c8e4718ec56e471f8c5a189c7f488bc8e3b14d48c0471b8c722bba093c0c5024d1c362ea861e8a330aa428c46f3a232077a377c10b213117a62f482ff05f228c236ec6690cca26da36bc52d0ce91ad6309863924da2afc90e8aee8d6318e435a45f18be21ac44a446d58d4223d417f88ee8d972b9c26a8aca8d7f04e4084452385f62c2a0aac1550a451aee0a880ee8d7319a43328b628d6b18ec56c46b38a420bb433c46b186062902356c65324cd1a96334866516cd1a86181830113191a76048831725dd1a3617e82fb11dd1a1626884d7187519f60c6933527c6398c15a465b862e0c541e8c15707a118a60b381a681a70cac069455986523ff224dc52d0935155e2ad80e90aad093e1a18559049e157a2e0d0ad0b81087e10f830d0ec9148e291855a899f2ccc2678b368c434a4c85d461f80d608ea30ec46f08ce025a07ec64b065603f22f8c2ff0602243a2f5c6691d5517a652182fb161d178e17c8669218a22a48bd459d9206167417e8303144d150e33485428bc30c0449a45c193ce133c4f445bd85fe28b22ddc66f0a9617fa2dccbdf09962f422cec3011205162633785510bfd16167d5857f8b2e16642b591ac866b192c1918335237915c625084f88aa712243e9454580ee49aa2a1c66516b90f0607c83c08a370a9c28cc1eb0569141e54782c91339123e23f848e89ff0aa415a84f58312139e251849682bb0574146834484db09b45dc44ab88d635ca24ec3e50b8510f614090d688170dfc1b043f9a03610f404f43f780ee1622064c5cd019219da13acfab04ea190a1f9c5cd081e19dc33d86270c46)) (q (ReplayFast.packedGroup 6 0x20a61d48e6e904f0b5438a8699224207ce79781f2904333b416a870f2202208426d809d029d0d86a18834081db03b41b090ec904b3cbc411ce17076637fa2a7c1d5089303ac976436186c241ba201c4590a9e3cbc01d83d3804237f21b0c2450b4a196420187fd07a617641f781d3056a0414316862b055620bc922867100360bb4289836109e60f7c224436186c2142a3fec24520da47f21e9c2450806440c20a80570efa0f4c00947478042372a26dccdb21023372076c1af065e0b54388870f0e261c543a391010db21a6487684db01d91e1e6c68d810b6e353a3b6cf2f06a720641d68e16829736146a985b71b2d03b60a581d503ae03b4976414b86fe0d4c287840720de0dec1a88347002e0dfc39c82452206169497581af0cb20d543dd82a728ca052a1a9c37f00820d4c83744599b12357c7118d9086a70dec1a8824506fe1ce48818353068e005c2d292eb035e19641aa87bb054e5194284814b856603a406f834504c2052c79781f307b237441d68dcc83e737041d68dbc82970dfc1f88363065e33b4410814b0eda1ff43328aeb0f0e347c62e414b88b2053c0a58457100a382c0f98d0e88b3116404e8ce8904333bc8408d04900b115c402481f9f1e43ca163c0c1058d20768168fa30b6e408240cd0111ffe16dc7c848179c1e47f2409c36d23d23e6a407d0d71ece09648ab83210ea6419c05c82b50c4e01144178ed927dd202e86b841709c24bb483387528e7f1cfc404d45f23760d123edc59f2732436c3ed4805a51e17d23c3cf990f0e1dbc4028c6b254120166208b3f109231323fec98312f648bc4b847fb88820e6c02785368ff327bc505922f13f117be63385ef00b22da23f2c7e517c62f542638bf88fcb1f948c584c918e51f968b98c548fbb039c78647d58b4a138485b80e9068a09840e9810515f61e6c6398c55192e13f4649479b88ae1e242fa898112de3db43d3479586da4a5c8c9478988ae17d43d387610f1237bc62d8eb900b22cf23c4cc3f1eda31ea1b0ce1106c11ca6966908c8d8b158c84d4455971a132c5cc424b8496128422a46b38c7218ec5cd457f8c96067c7d585a30afd12365c0836f171511ee24682a3091a2a7c4938ae906022bc456684d5059226ac3748af7219e51443de866908f62a2a145c28b00d64542246c48d0e0e199432987d50d662b5c73a8ac90e521ba432b8aef0f7a159c3fc818d0f861e6a359c7d50cca1acc3ea86310f861f743fd8a950f2a132c783448d8cca18c424687c30d161f443de87850f121b143f0cf9b00211b16332848d0f8618c434587bd0ca62a4c16487e124ce195a246c6c50cca18c43f287fd10122a6457282c90aca4ac440289a50f96123432a93512679202636287e50ffa1354402c6651003432c309944c8ffb19943188a93107e2b1c16489a10f624cd499e86d1123e2a0c9e583fd009e2b123f2c7dd0ff62a6426a87e48ff7194c18087d3266a36823f2ca9b0fca2a3a3f0c9a10dd249b23eeca930602247a3eac63b0ca64fe437486b08d6b1ad486547898ca639d42de86e9219e2bba362c6c5059219943c4865324ce432c35a86090dd226823e9c7d30fa91f0e3e187dc8f131b141808923123a2494209891e8d8b2a645488a9b08262a4a35bca83150e2a242098a808b7b484c564445f8f7a1efc3c4845e897b0a7411d43118a1a0c421b8c5d306e1126e287849a86e31374255846b097a0dc490045238fc2135429182f90b79093618082ff0fbe132c48641ed8d8a4b9c35b824d03d91a16313814d0ced16e634285b88f670a4430147958cca1e243d9883308fe05e43ca90870bc11ece2b286650f121ecc41982a11b0d1fe6318847f27261eca3c0d2df0f011fde332856521d10ac615881f905ef0bdc9eb810a8a47148c51f43c786de0f1a3f9c50d21dd1fc660a845318a11fb686e816f0dd50a2e2ea808305164fc411c438195322a4c1c08a9c8fd7318460c91e717a90c7618e89808fd328f45c88b8f27862c12112c53504491f9e12b81ac8fbf0c0417f890a8fa70c0417c89168f870c0417f8900885f0aa421941558a1a055218cc5d3085d05ce18c817288271354209475785121d5a2c2c6270b090236235808c8b0f0d4c24543d9803e161a027c50f07b1012e025804e85d718c46f2414d85d6053215cc2b927e503ce02580f28ee319a4a24445f8c664b42210c42108bd1826304940a85eb0c1417a441b8f82106a3abc1d3230d13fe2e88fe6859b06cc16644bfa4be45f208dc6e922ae1ba4417877d0236131425f864d090e0e5c1ea84b889a34c0c71a84d914bd12fe08d86e9105e194c07284cc8237134427f811b0eae1ba4361882f0efa0e5c243864d087a1ce4008837f08e6100c25f80dd075d1cce41780e489a3046c39984d10eaf1e443ef87e70ee51346374882f0efa15ac329818d267a0a0421e873909a2004431684e306fe08dc35581d88e674cd484387d302f2195c3de87610e66412c3e1875706062962399c7710e664f141818a688eaf1d843e1875706063d0453147df8fbe0bf4a3347df92660bec48547d38c76287c18189208f231e4418182fb12711e4651982fd12211d5e53883031301134699a8281267a06343ab84d08dd3046c37487910b3a046c374879109fe0a7c79882ff14b91e4699a87df1bf5178689985e10fa51ba608d86e90b3a) (ReplayFast.packedGroup 6 0x1e82090c0ed031a000c32984e321ae3d9c89b81c5212e0acc090837f00d2410428884090ce6156a090c65309c63d9c06f90d704f605740d781a522ae0044417832102e6107c293831b04b61bd40a5946f103a208c1d9812121be3e741248f70863734741fa85d885a7052ca3783a9103103b6076880f01da000c0d28653065e13346c782d32256461c7cf8f73037645c2169c003034a194c2668d8f01de0cbc0c582d3067e3f243a781c326ce0c4c18d820b0f410b4e1068003034a194c2669137044e3e7c0df8847203a16dc81542cda7e644c20dfc4cd1c36363c2018ff30d2a1a7c16987ad204a0fc423940ed8006069432984e321ae3d9c12c80ed031e0a648c38019018206fc1bd8237873e086a076c65309c6435c0c59043046234741bf90d71ece09649fe81a5046e3a4c0768010846f0dfc86b82370022436c076c25b0dea03b44ee946e846f0dfc32784db0437096c00841a58ca616a408d85b2816f18d410d4003834a03ac40780b7056a069484380e722ea01140758003046e13341a281af0c4e18b4197827b039639e43d041a5816e04140018011056a0aac11b81a502a2055c0ad80e9099a0b340f081dd105e09ec8b5801b035a0e548bb42cd9e8a363c0e08448834b02dc0828003056a0aac11b81a503c2077413d8787035906960828011056a0aac19785dd23361d4c3a78091099a3f740d28f45059a3dca2eec4c509c6435c8328d3308931aa44f840b7816e063422490d71ece419c0e29097101e0cbc0ad8f6702ba440c29c81af05aa1c5434c87130db208dc06f8059064204244108f2f1b6637846d291411bd5112619780b7035e0b5438a86990006063411b844902ae440c07384e3099a06bc17a448f84f6071404b83950b311126786800309c602dc11b80ef0892077c19f93670e9d112600184e3099a0cbc05b81af05aa1c5434c8237226e0bd66c78f2f1c3502de11b8003089205440ab80b702b613342718d8f05ea3f240e189f113f6276c9178a0c85eb0cf408086eb1fba3e7c0848ec525f60bd45938b4b245e2d82224c0490bba1ce486b8f6704b2203c9fe9137000608dc33284c50892063c14c8019010a03041bd839b04b6123a224c4c51d260cbc11890431a3a0dfc2248bd9181630143628bc88e730d141978003046e012426684e31b1e3a4c7b981bb0f42089c92b45dd800608dc2ee90d7099a138c6c78fc9038627c44ed86a9902628322eec237000644dc8ab90db0e8e3d9c3a9825927fa06fc821837f0bb906fe0c7816d037d17762628179065e08c482186711a3a14342ee844984b61bd4224814a8bbb2f646028bf325322f22201c4cd09c63fcc70d8d8f014e4b0c8128f8f048f10e4a2f42378bba100c082882f0efa0ad4315862d210e000c2d48011048e435c26684e3068a039c0ec9155046e1aa438c8dd2846f1ce41bf8236848f100c00185dd056a189c12387f983ae16a40828787905e03943a3c4e30e6b1d3c1a1445987360eba201c0030bba16a42be818d03aa074c0d7832f21ae0b5426684e30e1e1c4c38a87350e161a643a3834502ae440c201911d06f60d4422c8f2f1c1a384c8ae8e048e8f000c2ee81d321ae1cfc2d44041880e0102354ca67102629d2340c0e70bbf45d402245dd800616ca247cbe712c62f642478a5a8b1b16342aac077210a508226dc2a7089601dc84242538b1a01da098c0ef0262466a076c2530295000e0768429000643b2224c25b0dea094c65e882484a706ec1298f750b6e3daa214c0490891000e07680030b590e1e0e181c103763c6a163c2c70aaa0d12117c1c103763b246e38f231e3a3a44088822e859f00a40c38351106e06540b081b305aa1c4438786e12202060c01184da832b34bc69a85b71a4d061e4208053284602640b081b303060e1c16a40999a5a34c41d28d2a805301cc1a88029104e0b5400e801f0e1e37240c38dc680e72134413801d003e1d1a029c0531a81009678f83ad1e45000e197802525da03a41a28261056a18b407681050c4e49149cb814d05da096406f880b0afa131431593990dea447421482990132030405980111f56105428a80030ff21a04014c1c103763c9c78c85b71e41000e20a9191100a000c01a8831184a4adc60940038006007c0e080728007000c6eb8e391d2a3c9ca118194800717742ef80291c3e06ec001402980521aa438782ce88530ad4313862b0c5a0d140829397050e215c7f1801708511a0601a8c2b10610096859801110be2154076802500fa021414384a1230e063c00c8fe280a734ec1d28d3c80070b5438a8002804b217c07688550c82197c06f82b3226e202c8ab82590532062c08090dd041a0cf413086410cbe13140348861101250848e884a100a6015c33a8515004a00cc0dd87f9100a2032012cf3d108233b441888370f0e00d41d280250d021f3c6bf48618116421425080770fb5217e42a864107de197a42cc4112711215e7d584412731215607685ac90a333ac6818d151b1a35fc6ca80a125ad21360dd803380660ecc1d68f54806700cc7b048459bbe0ecc6ed484199c633a41d28ce4907b355c1d28d58906f34dc69f483583be43341a047fd90161ff20a7cd49042e34aa076c011101603b2054c0a3029d01ce16a870f0e2a43ec34c912100763cbc0398db5015236da418cd491aee16dc6b7482d8766))) (q (q (ReplayFast.packedGroup 6 0x1c46a140a58c46189430e91ab081501262ea8289071608ec30f94130dc500ee05281b904e6453401d400d82e618bca1c848a80070034001832f00a601240a590d71ece419c05c8259056a421c9f8877b01d601140d781d70f410126006805300060cbc3f284e301ca1a040d78049056a421c15580e70b6a08241a281cb0f410126001800d0fca014c27180e50d02063402482eb194e29e44c48c8718ce303c66c91930ec6510a072c00d01ca075c35540e58d020032029c4290a9e351a006c1a5001a000c029880b1ece052c0728105056a077415590cd0236065a072c00300a6202c0a5800d1ece056c86b827b02ba10f484b82b322ae20bc3a9826f0f220044072832106364cbc5a882a10ef2319a150c14b0ef2321c65384fd195509be159869d213235ec20d831b0a3e042a0a5d1df190e46346334053834a003400187e500a6052c08282b5210e07840ee82ab04f606b408d826e8297000c3f2805309c600340d28d8f045e20bc3be801102960dfc1a78041211108be0c681af065e0b2c38a869905ea440c38c913721a64d9c0ef4053834a43b2019c03300a50696006822f034a202c86b815b0ff1095e35890ca834b003411790870006095c97687e5034a09be65380111312321c6338b6906da11fc33482fd1d55095e00184e30faa0042117c1a502f2000c12b906f001a07ce0e983ee832f26246438c6708fe17ba006c00d032e07cc08282b5210e1d4c15585b30196031c832818283e700340cb85b300ea06a68ab8734832f41a4331400d8006003408282b5210e0aac1178197008e44bc1379177035207ca137c22f001a0ad48438105032e011c89780e906860ad431686270c564e642d6422f801a03a484384c50006065c137822f12c22f8c5ea868f164509be84380030f220ad41558627020a197406390651a6628544f686dd100108be2d98197001a03a415a86270c5a041400184e106860d1412c939705da098414c80c1016609bc11782b90f36329463282a114ed0ae662a8c9314da0a861b6817d1a5509be47d8a030f12284a0cbc00d056a09bc0cb801084df003407482b50556189c08280030cba031c83281f39a6626aa0cbc0e90c56189c31680030b5a16cc2708343068a0a1c42b819700250036006843503e600341bf90ed2086138a0f9c00d223a16b42d9837b0ad607cc153818123a107ce3208068801b1314001800d03e6194c27190d71ece0964159826f0532021406082a117c64c1c5ea42a184b60e84323942084df07cc32984e31ece056c15990d704b24ff400684c50316410c11886711a3a1524286826f16a20044001825b0aaa18dc8ab90cb063a0bf4545426f862e51ca0f9c179000607cc12bcc0f190e319c3ca8ca683e743b4006c011001a000c2d685b30c8213840cb8677063e19040f2818101d2063c250834500320a640428fe283cb0a9c8c381bf81be0b12006c0030b5a16cc32084e122ae1cfc0c0819703160acc0748345226e08c433884a10019065e46c88e111661ca44744185856616320c0d0db21ba0d020b2cff31b1e4c9c1d9937f2049052e6c78ff3264e0ecc812873f26fd03b66a88d4319fe065c6b540719eb60ea47b1400d89f2144c20a86f50b3d000e001800d00e2012415a81050556039c8ba8045023603b419f90cd03b503b6024908701ce45d402281af01d6194c19781cb05024c7c20487a08093194c1979067000e435c26684e31ee63f240db8049031a1c8c84b87a0801b000c07682b5020a0aac038800d0236048e0f081dd04f606b2006c0030ca603b40829087056a0aac03880cb001a0042065c32f02b603a419b80db099a3b147418d8f1e8a048c0e080cb1f92060487e8f9f02de3dca065c33d20ca3f740658f72801b0ad415581050ca60cbc0639065001a34cc0c1837f277627747b38ef71bfe35d417683c91d5d031e86b833f09c61d3a006c2b505560a8484381050ca618c419790651a66060c29c8f672086144415c814d05da096402383830036021405980c1068e1c7c35883a104b60d8c7ea814b10321db40068353075a1a543fb93771f3a3dc476180c702c9060e26684e31b1e3c547a28f730e9e0f647ee869321f644b2038c1a5000500fe2ed85f2803f0b2c8b8870f19ea44f4685400d80e206140f9801f02c200fc0068182830b387c0df801f007e1a5434c86e10db606140548da8837f3b2474883c91b8d01c60f281f3003e05840c186e1037e1a54038803a83e70b2c8b887151b921a6479741e59c3e009400f81bf030606140f28da9086e0f246ec41bf8dca1b8436d8695015207ca098c2cb22e21c3c6aa8d4b21f60f2a090c7c1055213e2080c74f02620cfa053c84d05961c5434c810119ee029c41441018e2a1a6438986d90e1e440487290812192029c74640ed8006194c19781a501da055c0ad84cd09c601d40d7818d220645a417a407582b6138c2668d8f065e04047e481c300ea461c89587a080eb3f2410680a503860cbc16580db0e261c5c741870b222a01d4137410182b6138c2668d8f02ae05441979137067a04043758fdd1f3e042476281210532095c7b981bb232d048626684e31c36363c1068231037e19c41bd837f080e0d3c1f887a30ea903b600181a50ca603b408d8189024203bc15d84030813203c26642bb83be0aec19f4403835e0cbc0e2827b27fa) (ReplayFast.packedGroup 6 0xf2006c00d020a000c19782b5210e0aac02d80630196031c8328d3303061a447b3837f2776277435f802880c716cc02dc00d056a189c32e85ad001a4bb492280e9068a096415a82ab0c56421c001805b0dea170c2e585d10405016e00692ed248a0ad415581052702189c026c62b0b3d003602c800c80931a9455e4039817a4c72006c039001a43b403a40398352003487684e321ae391c001869106fe00e4024818f058e006411b40498ba200f62e285c700ae08ca01cd0d71c8e4e948c392d4801b41ac074800c803b17442e2400d868a41ac2d98e4700060d0c32c85ad04b20acc2b4862f001a0a648c3808500b500362b485d1277e07ac1ae85c8800b30dc94691a321dd000e001800d000a000c00e8105056a189c155865d00724f2401dc2b50556041484386270cba032a01cc32f0dee1ed41a2834302020a4c83282ed09c6440c699940f06fe00d64ee80299dee3abc6ff83c91ae900760018005003a0a3c0c4802922ae20d2014c28f1d3e1b0a00ec005000600d40a8815b01d2036c33184cd268e1c6401c834104fe3a649fe801d086a0594008401d86820afc686821104fe0cbc2be85990f6e0e542ff801b01da174c1be80110052007201cc003000a00d49a380e90cc6056c266832f067a425c01c90d91c5e1e8201cd347067a063c00a82ac806b000c37b803500060d1401c80050dee00ec01e85890ab6384421a821a807b000c00286f7068a00e48c3803b0b3216242ad8441031e00641cd403b8bf6347201cc00521da138a016c401264900160018005001b039c3da85de800b000c002828f0b4600340828025856a0aac1b0400d8022000c002920f004a000c00287b501b60acc122818d2206483c84b81c90b4e3da427184cd051e00340d7832f240e174c1bf801d004300a400f401d805a350a006c32f23520074203837e800b000c0068005020a0ad431686270042435c1a28341099a138c0ab9397029a02e495591031ba6265c4c99307132100860029087000604149d882b50556006c3158627001a4194166802101de054410893ad072a16ba010c005056a000c2fc86710c4e003427185490ce9001600283410042009602c86be8043000c006800521ae138c2668341068a055c0108025086a425c38c80b901b60acc84c86dd0d1a00e44e7880113b500e605c832f003a0ebc37a841513ba3ab47c48e6722823d6a00ec0b90bda00749bf82530e410076038801f096a090c01d801d07a50096159834502ae05441a090d71e8e062c2ea804903d616bc04a91e30ad6163437180a50b3d00860b390dd04be0c4c105818f0dc6175411d94130e19001600187570bf20a240068005004200f401280df007100f606d806280730d0c08083130d7d008600182890042037c06d8035a2ae0402010c2b300060a2484c8005086a09fc3638757226e17f42fc826102f200342f6832f00c603bc01e84e30dea14e40468671009a143401081bb006a2f145258b1512a62ef40f380f91a15008670f803900423b4c7688ed71b6e3b54767834b01361082031c10702b60cf415f8ab71436246c5568aa9060601fa01ec003051210d489b85f9001a03bc271808d007a1c9496783ec809b27644c789d1139e26cc4ed821f278900f6001800d01de138c1a185fd0bf20a4c14486710a92110c0b94039906e00d45e24021814602a436c8697258600f40108dda800b000c144827f0d8e17e40069157059a0014012833d0dd60cda012c34301de029c2714005801a000c2fe8757051210d401285f90dea19c48ab913704fe1b1c2f6832f000a056c19e80e9099a16bc2be80ed005200b67ad83b31edd0016026841501de138c29c8549000a00b40148ced007200d40318cdf1a46348403280a108c1018e0268063123a07c4032842502223b1a031c02d19da00e404e806319de341469080a1196502766768cdf19ba336c67480ab196500a60dd917105961c5434c8f2f1bc60ecc6f34005800a34646708cf31a1202743a140059c3e21140028ed107663b52002c09b003a02a436c86df22161d740149081022238ec71f8e43000a38f2014ce9b1d3a396c83c402580060a2421a82b30eae44dc2fe85f9001a0ebc271924501be029c0128028814f04e49c54029806614e479e833d051209fc363832f213246449d8802919da210401c8cfd00c6107c108814102aa029c42840258006003401285ae814f17940324063813a43c201cc24904a23552014c0330376029c8b8809b014636e2012c5fd0512193c21a81e5075d0036001832f0ca6202c2d0800d020a0ad484392ed0c5a189c15593b1098a03a492280df214a006c37b8345029a0bb414985fd2206205c014801123220d1c197811b06c60dfc1a883f1009e00e40128acd092a1d7c3b58063036606ec6838d2719e234c468b870919da031412492bc80c727dc5018a0f13fa11fc28b87cc804b0cbc0b9841f079a1d243a587130d4e0b540128d1919c234940318d08804b0704012411b80662b340398841030e02641b681b3029e2652014c8170ca6004408d8351026200a41678195102606cc4d04131805220da08dc033005202640d9816102610036006834501cb03a4837400d80060a242d0818f086a00641cf80110512063c0b68019056617f414983af0cb2003492240b9817206dc0dd8d5e8173350c0e18f4e80e3)) (q (ReplayFast.packedGroup 6 0xad431686270c560aac85292af029a0ff41a291ed00c60a1c3ba40638b6200443d184c504b60d8c699868d2832018c36e8131142e27c45038729141904c686586131d5649b2091c1230c92000a091c101018e048c15a85a9000606242518069029a20d48f6821a82470acc09140998132432a080c01700fa022c41787c1008e4ec434d85b306f6086a063c003009a031c2e9927302620ad40c081008263000c326813102ae009a098c62b068a1f6c1a140c78006193409980c7026205b40b3824082671f2400141318566139a076c7c101da011a091c2b5055616a409140ed8bae3bc2063c133056901368ab804c815305cc0e081bb1e45013602690b70005013607684730006053c054882f04f6013409881550312074c1598183018e00420c1d3df06b6006a0aec51d193905562d48154826303b42398131009a03b42d4414d829a130a0aac2b503ba0aac0d6404d815220bc001804d072e0ee4417815187fa0ad2026c0a9029e03b4239804d02630dfc10d404d800619340e981cd009a0ad2054c14f02ba03b40a882b3015204c4001818b208e005c03b839304ee12b425b86ba81530dfc05441518b6205440aa41739a6206cc6a0415d81da11cc2d9837f02ba0044001864d01da11cc06384a90ce905762d9821a82a30ad469982ab20c904c60658130829f03b40a8814f08e60dfc2d486f303be097c19f801101d202720a7c151105e000c0a7815b856613d20a7c0030c9a0ad40f081d90c5a163c0a7415588e60dfc00889dd014a3fba0a8c0ed08e616cc008834501d2031a0a7d2af0689053606f84b8829706242d48834826716cc8bb4131a59e0e72076c003216e000c076828f051204c43288dd5067a194408281e525ed04c6076812785260a240018053004d046e06d80e90975040632684a10b3d0086010803281db455c076834502ae000c9d8802681db0d140ab83410266000c3e082a90cb6421c07480db01da04041cc83930c0a1df42d741018976427c29593490dc61bba076d1ab25fa12ea065c095010a0a62063c7a3233a027205ec81f264d023605e808d07520ecc7eb40bd9fa2358c1d68fcc81730ecc1d68fa8815316bc239821a813b027405483b50762362a054cd75076e3fba053c5d30ce2101c30140a5814a113c22b89e2814b281422889de814710e4404409d9fe640941d98d8e813730445e4845317f902663c8904b0ee502366b283a51ad101ce00c82ab086500ee67b882d0075014e3e0804680771a2467c401f806606dc4268d591aba0e946ab4005909a0262001c003000a007c0398105056a421c41786270c560aac073946b0f6a45d402980eb011a026c04e803b0b8502760d7832f0cde0d1412785a903964c6c26687a08137007c0028073056a039c04d86f5068a075c0e591528137007c0028073056a18ac001908701ce18b42e1866f0b9e0d1428481d70ad90236002801f00eb039c82840738fba007a038c05707b61df2032c47901160192014d0370b95007e0028029020a0ad4155801f051e1b0c1b0401f800a00a4082882f056a0ff415590870006007c0f081d900e2031c0ab81510b52067404b83e126d901c62d28360803f00140148105105e0ad41fe82ab0c56421c001828d050209ec98d8063003e07748fc81ad002201c407484e30d223d9c046936b0282096c2ad86f50cde027a00fc003000a00a415a862b0556421c140931b00c6041441783fd0022007c038c75300e20ebc37a85ca803f0014014801f0b52041439984e2803f00a4976802901be03a400281cd05020a348819087056a0aac98d862b035e000c19786530ffa16941a182ed102e018c00f801080c70dfc1ff81d0803f00cc039801e8053001400180290f6a3da4147920f0b9a06340c48063105e1df41199207223e4d243ec40638b9a0c4c81b803c805300140c4800300c600a486b81df00ea138c266822f018e20bc0ab81510efa0d04046c56f04be433404b839507c2165488f8625081501d66b085a5106900a60318005000601d4014808d02b60544266822f105e1df40388011051a1e8c24792eb02c902360d48029800a01d413d81c5051a018c0c481af0006138c9d786911ece0dfc06f9157105e1df40088233065e0234014825b0dea383c9ea855a805308cc89b847726fe51d42a8936b07c210142f3810b0b9600a472382d7013635146be8d011b0a365c6898581024d026e1d48f011d6a0f24703408d8466023412d86f5072a172c18a8e46811b4dac3db859880eb018c8764071a23e11ca031c0050312000c0e481d321ae018c2d484e300e20d1415980db030a4834417877d223e0dfc1d7801080e300140e990d700c616a400184730b9e216c032d11f0ef9018e83781f3000900ee1f08012800b1a040024035a05e30d463492f9193900369c285ae800b003400185cd065e018c032810500760ad484391f9000a04041a283430c560aac9d886bf09c60a4c83285c300361a448818d3306a200d2032c00d00c6000c2e6934700b5018e001800d1b9e17340318105056a421c31582ab2762006c032815b0b86447c1f2851280cb173437b8345263600f2031c0711b9e018c0ab815b00ea16bc2e68065244d01d62e6828900b501c62e68071056a421c976862b055603a41a286f726361712038c0e500c50196016860280c7173437b805ba256) (q (ReplayFast.packedGroup 6 0xc23d8117051e167414c82a10e36432a150c117000611ec14782990b3a432c936829fa84a004214cc00308f6194c3348277025200442d4837f19a6185459c836916590a4e18886fb0c4a0cdc9af428f8c8e15a47d5864328b61c1c294859f065a1bd412e8f64822f000c23d8653022a167408b8011051e499c31887cb0ede11ec2b490cb0c260a4c9fa905d077e0a64a128a9b124a2b948bf8af285332b14541891f01f213ba149c293157a2b9428e8ac88527432c30886310fa21e14a2b80490ae90a3e08b800308f615a432981150cd209dc82e86b6822f000c23d8653022a045c14486ad051b167423d828d285618c43e890cb0ec618e49368f3715c10a362ce82568513167423d86690c1e09dca158289151202d632b845f06c602d2144c4cf099613545a24117800611ec32981150b3a18c413f93b7050e1f4433687850da61ad408b93e105121354549428995ce12341a441178caa16f436586b70ac60a247ab8ac5158e247c08b8a1c85132ae4a0a8aba850f199c334860f01462cd4595939116990a0635a86690d6d09fe2ce827b8d6218c435b86690d161ef456a865684ef199c3348a8484e72d5449b932d161909be2e683910bfe4c6c00c842a84db042419b936b265d097e001847b0ca61a4408a405d8b9e191c9fa86f500b9094e32493b70441093e333861909222cd2110c0c90ce904a62908547044204a4908424d965e2d5c9c88b3e8493148428685e6822b04540aac3f3064e1f0419285cd210e055c6e7861d000617340ab85130c424edc2718155233506e62b7864700ee470c0e48594822b000c3e182a90f82092421980030552071c8438179060a0bc40f182f301e206e45508aeb15ba24a45678115056e1b3a0dcc2a9038e06e41268ad526b909365118ad715921e7c15b87008493000c3e1824905521f0421781c7210e05e456a935d15aa2b94511892515e62b5c5648269029211fc3dc872d06750926843817900060aa43e0842f038e06e692d90351d52496c5cc934d1719052e0a581b9149105de17b8177048f48ec122c241021506e60a581b8848733f486483b30a7d0906048820527ad08f65da8fe1149108e61b791631ead082602f9044826337ec098875a806b00d40b98fec83e708240f9423788d641d44238418845f4dfc2ff4155a0ce05520f8c751079e07c2080cb6103ce29d2046cf852849021604683a1073e025404280190201087e2d48186843701dc84283a284234c6c0ec420985f60bfc58941f3946e0be452441f18bd24ac465541e58ac6160c3c9857683c32edc17c8b6a83bf15bc031d41900c5048e2b7812283bb15ac2cd41d7875e075401741d1a7524e9c9d541cb849a0bfc0dcc301122900be01781b91fde0eac7f241b987620e9c80241a9835218d40d68107053e1d44a26878d0c3611fc2bb8bde835b0db41b48abc835306a4083943304da2dbc4aa80d1179d06a655c836b1591069662c8c6908a630720cec6331bf64ac48dc8c60832f08f411c4181898a4614266417382e6060462f4195815e3a1a0c1c7d10f8e060a0c9c3970ef9061e0f087e703b9061631181228307319c619929f190d06061b4836d185905ce1b5836d1839026e817809a82b7173c2e14157871a17fa0aac1d50c0105462f887ab07f6053e3ef87ae82970c0c17f89508267024404081008237024408d85a90de504c61fd867c824f18cc89241238b9a170a08dc09101020a6a080c29b032503b66f88caa819748aca2640c78af637c41b78c2e8167199c3348b5281631de49ae86670062311a053c62b00c60ff2051c6670cd22d3a03ac8ab1172237426388c880c70f6c0e840139866319c65586c5194d000e00980030fba0412029cf73036e3f22001c01300061a0403a80128007004c3ee801301ce177c02982b50026000c07580dd07aa44ea02bc7ff1022205487c8802809b0dac1b68c1280732b1c572881315d100965798afb10262b3a009c0130e0e000a009c003216e000c009810500721d140c580251e8e4d1c02b85ae804b004c0828039031601342eb8745000619441538069004a015c662402580a200947784057854e4b1400d404790b6139a01cc2d90025009602b807d0116500c20a4013802600941a2804d00c6029c01c83570146011c0138002814711bc05884148073000c0268013004a00e4023c7c101ea011a01cc0cb1f550096093801380c6004c01c80a3004a16c488e801107de0272012c14b004900e602680130072015402887c1008e4e2407640398006018c1cc80130166447440482b300720e5c0f585b3031e05b400893df013902ce001839702a100e60ad81e10b1e0762009c04d00c6091c063803906ae004c89b80b2818f014402b80b3a23a1052009c35700060ad431382ab225e006c1c9945f082a02cc009403980c601340018399072e517c0638151056600e40c584e680730acc89b839928be10d42508497082a4f7c24284b1212603bc2e78038818f018c001864d0022031c15a80690312074c0c1809c818f000c031839707f9018e02680030202018c06383450236032e18c8774818f040403180030526009a031c0030c92018c1598101018e048c2d8804d000601a409881eb019600441f780bc8197032ca2f821a826301a42438fdb255e05341a2913723da1052031c101018e048c0268003210e) (ReplayFast.packedGroup 6 0x180c46b85c280970c0417c893c806340dc33b4029800600a43a2818d08f617446d682b50062447c1fe403180520634001874508f617440188647112236b402592d507f215b48f2828322d614c47d5404b8052063415a80030e8a11ec2e880310ad2191c6d6804b039a050c9d9404b80520634001874508f6174401893a503ee224411f806b01020cb432140318052000c3a2847b0ba236b40c6820d0ca600c40339041022e421c15a862d0c4e18ac155877d00e2029ca32834701621b240fb809701aa08a402585a9030e039c06e80eb00ca390420a912f03023d1478a8f731d8a386c741902502c2008c050811100c203148ac40d58062045c32985a901a9045e01480030e8a11ec2e8818d21de0a1422e8603282608fa06ac00300521d1423d818d03b61b2410940318052045c14281170052063415a82ab0c56000c3a2847b0ba236b432980310efa02c4131853501aa44ec075821e806300a4001874508f617440c68117056a18ac313862d210e36b4091877d0162098c56a815107ca00c20a8c2870d6204c486541238052045c141818d056a0aac31580030e8a11ec2e88dad0ca61df405882630a5216a40c380eb08ee054a08bc02900061d1423d85d1031a08fc0ca821281630f842e140439dbe19d2018c5310cf21afc2854029800600a401886e90b9a4ef4939403181624f9c00180290162048c021803106e2045c291865303a20874995411781620a9c091804300624ee40cc8117000616740a8411583920412018c0290086174c3298031098a133428884ab02b2440c11b40318052010ca0780030b3a048c008811500621ef208ac657219e184c31d8c8118e230f49508c788087048c05880430006167410a824d0022192c153800304063ca47d284850a5a10cc1ad814c808704540bc81230006167402180030b3a02c40918115049e167400881790406097c31d8639168630f460f929918f1097e5a88098849f192c1538f2500220dfc329803709c6075c22286750a2a00c43bf87bd0a82195c867863b18e1093629284dd2411080e32981512656074426c804d27ed05465a886310f62432c36887670c2618e40a841e9817a0042031c23300c6006a09ac03d00aa08cc24e801a824700a42e680b127ce192c2ac8f090cee19d4195811502ae38dc30e86ed044213cc6e74115820a02c2064c4f30ce902c60588029000611ec78485cd0ca6192410a93b7081e1c1c38e8675022a0a4419680c90c06097437684011b9d02c609187d70161048e014800308f617343298157016a045482f846908e200f405dc67b064e0c3a05ac5cd02ae062400180b5030a07a411080bb0c46048c7768e37206e09bc048867b03aa04d48cd41e988d6119c0f48eed0c4619dc9cd867483d338dc81b8091039f14dc33d4185830a0f94091418583123c2400d40b58b9a055c05a8185044202ec31181231dda0f8471b8091247a40dc33d418588d6138a05dc2210856061205ac0ad09c502c6014800308f63c240588073210e3c242e68003007a08cc00d9037263650642e1867b0c060efc222813500220cc454d8a9d1b7e2a42058cf0900e6421c2e680eb007a1bf49208202805302d4058802900061ba40cf82a70ca643442b4819f0c9e470c03b80bb0735045e02785731f49010e3ac85b8805302c40a780b1016a131432582a7033600a400190e3022e010c00a801700a201f42b9829b0c5e122c9dc8707283a4bdc0e78007041e1342021c073016202d4262864b054e066c329801b06aa01dc0f4824f21a20b14160852f027a19d429380970b52004402180bc8337192c194819a822f02c405a84c50ca600dc90584cc805302c415380b500521f0484381890c960c8c85782c30a7a12fc03b824e805302d426280b1054e000c082818900524ee406b81c7000e03bc2199085283a14949044029800602c405a8653022e04140c481790b3a192c1538029002e219c126848b0c5e158409388ad28f2230a014c64b0436006c23182331fb2093c01482c0849f131400381c9103e0042126c8b10996231208bc037022e13320f4c1050161072e3088126816b02c405a814fa10e1f041538334816b02c415380030c9602d40cf86e90ad24ef42cf80770ef902d60a780b50396000c2ce80b10c62433c32b86110c1e18ec3e88785020a05e42bb870718f1053e05a80030b3a18c40a787bc8397000c2ce80030c62053c3de90cf0cae183c30987d10cda1d8c3698151892225b46248b8f16764f2c629414f8ec21a2c334824e816b02c401b80b500061674058863100621ef486786570d7218443e8866d0f0a1c1408281790aee2d6c5d58ca114de07a464f40318c621a2c334866500622cf205ac0030162045c2ce80b5219e195c31d8609187902d62ce86310f7a1f1434587830cd2183c0a780b504e614541a6414f8c621ef4345866902a2053c5858b03161a104c58241518c1e19a41268b5e829f18c43de868b0cd21f143c18031166e24cc3988b28822f0a9c0e38f290ef902c605882990552421c0c4800308f6045c3e0824905ee078c0bc825f0ca618c421781c703721cdc150866702a21d443d585f1029e072c2b192df047105463c6830d1be21154393879f144502c6001829904be0544843818908f6045c3e0824902f20aa40584299822e1c1c3eb829885432b142658ad28533))))) (q (q (q (ReplayFast.packedGroup 6 0x30c334807110e2173c1ee82330b85030e175859d0fa21d8c5688aed1bde2b7a05ec0110b52138c266839f284a40246318385188502d6000804f0a1e00a4001859d0526148409484c501d603a42ad8071022e046c232847d0212164c17240ab8ec61ddc04e80ab016325cc4be8def12fd02ae05380ab0a762bb2055cc6d1bde322a053cc43189e212462c409d96822d2c6f78b58812f00a4001859d15f202cc0088af506920db4568407b85d602cc039c7510f1a2be46f88af480cf48ac249401d870a3ad2005c2df0085000600093b700020074154933d210e01bc0c481790f8200a400181af00164a9c87691fb20de18fc152881703a607541bf8011098a04842a38473085e03a406f856f029e090c061803b040a047404b802500720b4420f84570e2a06a47d68f8700f635c2005c001003a0aa499e9087031205e401480030296002c92390990482019c03984e305d60dfc01184cd19a2060c57a40738552143429085570cf60c941f340678bb24e2c01a400b8002007484381890f82092400593e702a9002e00e8001210e06243e0824903a1000600e908703121f0400084a305524cf412382f723a616fc38384988003007484381890552019c01481af237a43b48fd906f054a205ca1e81d506fe004406c810b023211cc019803b01d20b44121870f0e2a047488090fb0d32439c8408001001644840c882511a29019e03385130cde0074843818905524cf412382f703fe01bc3e08029000646f4217856f016201cc0ab905f08e219ec193809680e7144c1bf815102161b9c08d936b01d6054a033c029003a421c011837f05524cf4001814b0312091c03780111b9e01cc04e812f00cd024e28483e90df2024c084850481430e140f240858c6607c2011c1730d0d008632282a7058a037c863401d80464cf400e80210d0a4f8a010c021216e00840018707005200441bf85a908e601cc0b981e1205e3fba00ec023267a18ac3a280210c92000c05a801c8047008432486d701420084014825323f6050c04282a70006008c10f80710b3a004405390d1033213ac2b080aa814f2ec40538b84815718cc3d887510da21e347c08c2712ce2cc49e58c22814f2e845da8ba9078a4782042c021014200a412991fb0109028601090b70046000c2ce802900e60042042c0710006167406a821e80e70dfc23985a902e6334c7f7902f034a057461a404d8c2e04ea011c7070043000c010802323f60464837863f102e11cc008837f098a03ac0748243010a01343a2818d267a0aac05381d904c21f4c01c802500e6359a026c02320de037c075881700220dfc08c91fb08e600ec0748243023a000c04284c5004243b431f8029035e167403980a10672013415382c505a2073438b8d5d107a02ac88a40a18b3a08743e58751284a1e5c3c687e90fd50136239837f010a16740398339009901ce3198635047101362ce837f08e61d443c68073033a509460d804d125a1faa039c59d159206b40684023804200a40118745031a4cf4155828b006a0a2c2c2810d00e5008e01080030b3a01bc05e8029035e1334271801106fe05cc6fe80a1054e192c87182d104063e24388802302c6085c08140a195ea01c405040bd817a01bc0108029018a0a9c0cd8037028603f2062c011018a1484286855708d20f0c08481390cf503160b98af515a248ac24987650f1a2b048f38af8817b074403780bd006e043432582a70052084205ec0290042000c11b80c48043000c0108745031a4cf42e88627032e02d60fb8043808619da039c37f0b5205440578186804302d4876906f0c7e037c0c28003016a046440b906f23f611cc008837f01d603a412180bd01be18fc037807300420acc223883f109e20ec421885328aa212a042c669010a18546568ccf075a332a042cb0d16aa052449b4021835e04cc08880a7021207640108333001e0212039c01500e508e610e91d712d502f605a906f21da037c31f80bd030b0a9c08a82c4817b02d408c800303b502d605e80b5006e07440c28104816b02d411c424d96ca2d2c5988b6116b251545a0423d98fe317c6f78c94847302f40148035046f1484286826d0e06141205ec02900de043405e82a70c960884108c12502a300440b9809c82231b2410840bd80520434037801106fe05cc04e80b5896602d415a409d8b5237fc0a88eaf02223bdc07480e7017a0272080cca71952328c080926084070bac03880111e4a133403481730306080a10fc59d185a329c5b08985191a040407c83c50c1503f632580fd1db20a4404b84711f6d03462a180d10a863aac23f8ad681a3317462887f112d63334068419da84a067210ecb8d174614745c141018202329a109cad10d062b7a101cca716c229d463f8ca303ce0e147c141db85ba47f2062cb510b3a0bac3e58797018a2b020e8c029006906563338669161106065d78bb1170a2e7c5d49455172505866418c63098e326201ac37f002213342718473006905464c3897d12e613f44c2414391d61fd4438882b114636ac468413b8cce19a430c80a3165608e459a412386de0b9a08bd44d15a103560508010818b2a3457a8a2515c63cd457e40bda6fe02f2053d0cd0ced028631987510f1a2b047c091e70aca32aa038c6690cca2da2035cbb7175e08f45d84067821604ec12a406597422e4c29d8ba880c3) (ReplayFast.packedGroup 6 0x1ec776810188f62bd44d780cb154501ee15a81790b3a040403d869108f503c6175859d1cea4fe413b82570ea21cdc265878d1be226840be80f0820304342ce806f06fe054413b87d70d6903c61648a1881c72d9449e8b3101c62c4a069cc95130a05245d740d184ce176c2f987a70f324f0c54640cb944a2be454682db15f901ce0bc8001016e031c03986691519031e000828920660a3205bc2eb02f209ec0c0824d0cd21d443c680b718d2031c65440c593e227945038a11141a51544fd40c387822b8a060c4c715d902de05b8aed27f2131c56840b79b422bb45468ad11582052433480b6817b170450389fb098e27c2046ca0d13f626ec4f289f108fe19a490e408588f626ba033c47b154500b62e985af072217fc98a914501824c5c0e7401d88e6026c1358fc480030004323801d05521f0499a842f210e00642b581b90242091a014c0771fb2077200ec0010b4a00040148b95003900a600e93b70052000c0168067009602cc57a82eb15a21f443c2803480cf007400080030ad2516c9de8193238500d60088f9b011900b6383801d8002169400e82a700ce00a401680010c8e000c3a281f3033604140c48e3709ca3d9403880fd0ae10076000802d00ce00a4001804b003a4cf431582ab010a017403880fd006a006a02ec5d10269007600086470006007402e4035809e00d202ec02900ba01c40018067009602e657a8ad1013b133414f402d805202cc033800301721d140f982eb0fa21f2c3b1876f01620274266802c815702ac008405d80ce0004014805d006902e6033800304ea0002050caed20ae2b7a033c067006e019c00080a10afe02e2050c00100ce067c153920d0c9e0b0400180a1120a066c3a28029149225445d7887f16262e845da878101f202f41708b848173019c3a280010c9e0a9c0cf920d0582000c05090e3120a066c09b8029017202f403e87f5105621c447588d111da07bc07c81e704d23a8205ec511027a0c2c1fa815901be157a05cc19f0c9e050c12584a109160d642cf40a18ad20af48e183590915019e0338001208600a400181f305d6017403887d10f0a2bd456887e10545019e050933d000600a42c280670097012c4a882fd1625019e0598ad105d61ec43b3802300cd02d632386fa814300a40018001051e01c40f982eb0f621d9c56082130021021632385a3010a3eaa04bc647010b190ca0f859680d7516c96a401d8b4614cc7d54001800242dc00e402180d60ce412140018042025c00e8021210e06240bc82a9267a1f040008003254e47ec837863f054a0044262808521321b1c2198fd9016a0bdc28784890242140c2b08515017202845c88bad10262eca050c0a10be22e8c5c684570fc502e60129087055242640788179017215dc3c7878321aa00e205cc5f10172115c3f1903112d502e66288c930e7631ba050c5770f1e1e0c86a8ba70142176c5d240b58df6042a042c0210f82021400040ab86da15ea010c01d0156358408a8021003902ae00e8001000643b405581db009e051c3be40ab82320072050cb97174a18f4050406b9aba02e441e401d803a01ac04bc745029d01ae00e82a9267a000400e806b0ba619c428782a90f82025c1238019085d025e00e806b0002503c0aa406b803a4cd40358649003a0aa43e08001085e071c9458fdb093605da035c01d05524cf404b801d055200a4001814b015601ac15a8179213203c405a8665194e319c6558c87193637c43068dee816b0bac3d887d10ece1e1411e80b10f4a37c464c40ab812e007415487c1000214442178019048e14842a940a78552453c0858de90cf5025e000801d0f82021688f842e80c302cc065402d8196029a00ec001003a174c016818d267a4f8c14286270c560aac24f8061047d00b6000801d0ba600a401682a70336021408f82152172025c17593b906e204140e281c90c0e02d430e40978ba63c2430e87b2810b000400e85d321720074016864b00020a9c0cd80030b3a00a408281890436503c2668065016601a400884e303ae111404b861d284a22e2032c64b01a500b600e8065000600042e990b9005a00a4042402d8006192400580010e0e174c02186ed010609f4301802d1b9d021657a8ad101661674008836d01090196014801d000202ac07f807100ca000c06140ab80ca000c2ce802915a200a49158af50166133470c8010812f2d844c28c8d18fe09c464a4065803a503c000401d800200a4001801d0e8a175c6d690410efa0bac027806505d6013c57a80b30ea21e3405e406380c6019602580651625018e05987d101561ec200ec0010052000c2ce801d012e0a9c7cb93b90166066417587070ea21e7405a84eb00c6158408082b502f2049a05ac7f5117221c4468853b11b9025e00e8001016a025a05ecad115f20314875406580ca254205ac50f009e3ba43be401d816a0a9c32580030b3a0004014801d009e00dc17580d10cd21f443b180bd047903f646488b900ea109a068c871127a2c4c51b8b6b16b2027400d81490ed2066439782c1060a4ce200ec0b5054e192c001859d005202cc08682eb0ea21f443c6876301a205e400e40d1820a02d200ec0d1003a37c46418c632326004200ec9851946323463f80f9002216a4792801c80e70bac2ce807281a32d946f88b60818b0db400840b58002025c0148003016a)) (q (ReplayFast.packedGroup 6 0x240009087055244ac17b402782d6086200ec297142a02f44cb89bb1296030a004c0090c92007401386d70085009e10a93b1004e02041e84043808611ec0048ad10e0e2bb40258b5115ea0044269942480c709942f14043803a00243248043081e018c12e938480d717343014063803a002432480010086103c12c80618b5e0e4201ac17d25350076001801c805723e417e89b4803b00740318afe803b0074004800100c6012c030807100562ebc31987070fa21e1401a8b92805701ac1f880630002002400e806100e2012c0158a8d05d62bf4345866d0e561e9c36989af04d63684576885d15ea2b440a480b706764ac494d8d4d0be60c1c184837306ce05ec226845b0f9e03cc360406b8002002400e806100c6012c0358bb5175e2e1491a92b080d70004004801d00c61c1c030800100d618cc73a406b809601c4060826b0d161e9c04d85f480c70074004800108f601862b4945b25e100760308aff00c22a8c030801d00c600042eb804b00d601c473a863315fa1d4417185db15f101ae00480630e0e0184025800128562bb40598af50c6619b454686d31b424f2c571406380c2012c57c8a8d15822bd4334863300f62b42030c0010e9a11ec004802b00d60184a1581950fa60e02030c06b00c200ac03186690c1e2c0c5828b0b27222c32031c7d30c621f443c28a9b15222a6454e8df108a6018a035c2c900c300ac0008061138e26c447a866905fa00044e2945109b226f2030c02b0c62000403589990cd20182035c2f9060223ca00ec01d08f62bfc000801d08f626bc23d80ac803b01ac57f806b15460004015806b135e002400e942b144a099c0598aed1b422b440a48a8d15c618d4240858b28b21454351401d80d6000401589af0b3a00745898ba914922e14334826708a635343198bae803b0004015806b135e0a5c2d5801c80d7167403580790cd20b2453e4079800218c43e88785059239d450c8db1153901ae000859d00562664334863100c31f443df89a9286e433a015c707001300ac00480611f56190c877814100d6000c196406b8baa020c13c825d0c3e08ec206860280c3023c035800300c1018e0de8d4c80c3023c03180610056000403c8071017101e6175856920ba02345468669010a01e457f408597262ebc5d48b8522122e7a03cc66904d63534576845315810186047806b0006023c03180610166000417587cb0ede368457180f90141018e01580b5011e018c035c0030095018e0478009208600ac323810f00c624141f5820d000201ac03c863300560024031904315be0a8c4958ae306f22b0203cc071000226ec49e8b4b16d221b45a98b3109060f1431987cb25364ac4928879702fe0d9407b81ec80d7329c5b08985191a30b407c83c50b663af2031d0430c8e00042b485d11f56027c392864309f613049cc400b8ad217442e2816f27650026001802b0c8e00042ce806300164e1423d800915a211ec57a8071013900267d5864700164e1423d852115ea26bc151922900220024512817d04ca20cc03c878f16962d043b3919280132e4c004922c80c700ac000806300d6000404280710b3a289457e80b715e9030e0f38f7c811b02f4046406380c611ea05bc565012f05f4093408f812e023a03fca0100fe27d204bc0030056191c035800b270901ae015806b00cf00042d940639f5615a42d980968057000c015403f93ca27fc5068a15078e27c2018c5650ace2822015c02b006211ec01f806315a22b7c5468aed12562a8c05b806726c2030a033c47b15a22b7c23f80b700e2012c560921d15e9018e23d90430fe62b440318af5151a24ac5608ae301f24754952403f805611ec038804b000226bc175868b0f4e019c57c8afd15fe09ac01f40c1800226ba047c00308f501365688af900f62b02015c0310ba200ac392804d0182023a062d1db18bd023e047804d15a22b7c347892a811f00c42e8802b0e4a01349b0824c8057023c026802a81832b4405bc0c115bd00ae1758061125602cc17e8adf15c600ac5764061927a2d4c5a58b591682131c0898060811f000c0268691011e2b4457a80b315f22a8c0918ac0811f013402580b305d61a445b28b6116822cc403dc36f23710136001804d0cd21ac400087d321964fe4265911a809b000453e82c9133100c60018001020201ec02682ab0c56189c0ef815b07ba0f5c018867e80f701ec23d80710b3a035457a407b80f61674000804d0c5a189c85284b3052e16ac13f80b726fa031203dc00100f611ec57a8aa3135e2894031826502fa01e4071407b809a0aac3138001096600c414b85ab00f62894159806f041d01ee02680010b0a03c2026c003009901ce6438c9b098e319a026c07b00020134039808f1546031c07f808501962bd2063c00100f60134039808f1546000473a93f915a22b045468aed06de131c99f408f8b3a11ec07f808f206a0a02047c2c90d6202f44d08e75011e267a039c59d00f601cc15a40ad95f228940688afc80c711ec57e404d80f60bac02680c700c50136175859d009a018c56a825680f7000c000807b0a4214341498103015a11ec2ab80df01d611ac00885af26fe0dfc0b984051cd23bac7f2410380f60a4c00085ab052e148406f80e901d6004411b932f0252013c9bf847b06f64fe42028e271cae070c4a5407b80020ad4895818f02da) (ReplayFast.packedGroup 6 0x8e0308e470079004e02180090c960004009915700ee00dc0bc859d004602f402f803080470bac011804d0b3a4d7402940138012455c00e80770002010c3258559006e38dc01680128047008c038859d0ea21e3402e929b01d9017664a80d316c229d40318bae80a7150c04c82c90d6501362ce86dd00fd012e2d781e8803b00241538053003a4ee4000915701ae1c1c0d09233003601f4a0e923f00120a9c91993b90342006c03e90850e0e0004075837b002216cc23c825b094e164200ec0530012455c000804300f600dc00e818b00e6017402a80170112013443580750cde175c049804b08fa01ba00ec0430002461c03380090c96014c021807b0002455c14b803702f20a9c160920d25aa425c06f80dd1c5e167436e80bd003a01fe04c81cb00fd00c601880c480f7010c029800922ae192c153807703161394033807b0346001c9b6820b0aaa02340f4808509c50236000835506ee14f42eb804c810b0024153864b00a6010c03b818b00ce01ec2aa80072086021409281e8810b010c03b80090c960a9c821812500a6062c033807b000e00442aa825b0a9a19d203dc0090316455c32582a700020b0490692d506524c3c06f80dd00f6175c02684a10a8a006a03dc0090c960a9c0c581250aaa07a202bc81b100e200c265805680ef010c004864b005e122c0218001259d01ce276846c80df01d407e944d219618ec453405380120004a1480090c960a9c00080530b56010c86c8167000e18a48d88089012a118c1d180df03d1014e00491570c960a9c00082c1058a0ca406f80dd0b56010c037818b043607a41aa837708c6175c029406f8012192c15382c501b6037406f82c10652455c0008297259e38dc0178e2f091600dc05e87a11f920ce478a405f859240d202cc07d053a445a009c2210026373a025c1310095014e02a804d80a201f425e4043820a0022017c001233100b6096802c80531164008401381921bb2006c08124b90026006864900120aa43e0802900261214296814d00ee1462009c00905520bdc0148013001a192400482a90f8200040b781fd03f207d402c801b08f6128c1748fdb00ee0d540a68de9044a042c179908702f208ac113822d0ce2144c20a846f1d9616ac71780228053003432480090002010c2429199210d004e383800d8006003402693610025008e50a8665005d004e00480230052026c0bc87c1009a00340c584ed05520ba423d818115ea004c419929b0f1e0c043b380b0805300243e0804d013600340c584ed00021fb40bc802308f60aa43f985210e4a14349b08503045a08c400d82e907be0bc42d5835f017e131401480eb1c5d0136011847b0002052c04d81791cea4a6c57e4031a53601ca014ca1513ca28344f892b913f5008e006800900461744095803109fd008e006812b0002002400682a9004615a49da80288047000404d80530b9a0134967837700450136175800100a6173414b800d00de14847d585ab00be052c0428aa314f633240268e7480bf0024029800d0a4200042e68fab0b56026c3f6829702f2017c71780e701d60c4202fcda11cea4fe44d086a109964d72029c09b0063002400093a3007900a632385011ec9008e2d58028801b002415487c1001a0bdc011940f0ba6010c0fa80310c8e3eac3c580690c3a14dc301843f04521052018c0010012003401182a905ee00c423d804302de421c1138001281e324402f85af099a138c029405f93e223fc4e589fb017a10b201fc0012769008e000800905520bdc0b787c10046191c02182b1013607ac23180771fb216cc0ee40238002002415482f702de078c00685ab0086175c0fe904108f632448438179044e00bc71780eb00a6058464480730bb6008a018c001276a0022011c07300460312017ca15006223fc4e58a0d0602049a014c011073e138c0149059005d00a600884cd09c60592006c00905521f04006804305ee07d401490ef0c863eac3c580790a2500a600482a9001a191c021812500020bdc0b787c10136019c01481ea80470f8c419400d80120aa4000800d05ee07f423d803f21de1754289837f0b5e004411780231fca017c7f592150bfd01e62ea867301f500fe006800905520bdc0fe847b000205bc2d5803f00f201ea009c073002501ee15482f7014e0bbc1bf815080f302bc9dd93210361017e6108385191e30c4655403f942a00fc50b85db142100360048079001a144c03d9086801b002415482f7001a4a44123400d8002002415482f702de01bc03c87c11b9e173410081ff0466003400d85c3228a4c541ba90a91fb20d44260810b27de11c431b82f30ce61574262808d135e368455b8ac1144a213402f408d811a0b246d08507109a2a4450c805f80be2102046c6570f7a1d849fc93c5134101ee1548dcf011a42640b48244801b17341c886031e7611a42a580bb001901e600482a900020bdc0f1807900f62a8c04d8179011d026e8438008811f052c53d8a2515a24124571407b8296265c4f888ff13fe27944a586350cce082203cc00105520bdc03d82c927f22a5c3e18a9d00f22a4a03dc6b103c6000403d908702f2023c3de86570a0e135c4d0408f8dfe1d8404782ff0f3e30a4111408f93264f144c8408d85520bda042c297132e23fc4f2894b00be37d203dc8f5138627044e389bf0d4201e633394788087))) (q (q (ReplayFast.packedGroup 6 0x1c83790b10c7e003c019c4df0025003e00390b10c7e000c00080330f76518c01d8049002a01740074049803a1114003863f00061eeca31803b00d60dfc000843500d243bc3428858801f001c858906f0022137c006800e807742cc12c80268067001c858906f0022003426f800f000b00a4003906f09be0004858801d088a0044006801521da18fc0018004801f001c31f8001134e26a402989a2800b007c00285f9216647f40198141001e43bc11382a9084500ce0009315228a0a549678537001e0acc2578671009613dc84c401d801a00740038033216641bc26f91fd0282500425288da803b001c31f90ed006642cc83784df23fa0504a00803b000242c400a854d0a2a17f4262801100b2016c0318049003a0da4564406380c6355c0dd8f4a80c706dc2744059800e43b401991fd20de42cc0a084df0bee500201dc7bb06fe013c1bd40338002001c858801120de016402f8e11001a005428a84c509be00a40308063006604fc06c4033806600342f6803b00b621346bc8d0f2102363435e843104a216049ed406380c200a4003906f09be0004858801100b2017c708800d002a145426290ed00b6007c2fc86e70ce1018600380eb20dd017e8fe8006807b001c31f803d00250166003863f0cea001c837802901d60004858800d002a18fc02c8001000e0044858906f098a145400684df00b726844d289a320f626a202cc0a920ee0dea029c4c900a501564cd814911e1014600189c911fa0c040148a05002201544dc908713de05e4028405593de00440148a0509a619a400189c911fa0c04a128a0a80a3134c0288a0a80374efc00d404d801a2a1a025c5cd00da016a01fc00d158d00f625684a707ed009e31f91fd1dbe19da00dc0070c7e17448fe939f11223d0c33b801b019e011c187400b8c7e19d433b803d21da16b42b4800b0712009c8c19421007e05d481b401b83f6012c00d40478106020419640458122020414e4031812a5082013cf650dea0e22011d0b3283e47f2010c09522c100560d590b28027383c33a400d801a42dc003400d801a00040018021082e004c00a4021800600343e082a70002022c03e8013000e192c83790ed008a112c262941d011601f443d88c311aa01a443487ef1136052412184750d9a051c4664015902221ec16488e6801b00341538015258a4ee428d8026801b005400691ff000d00368ab80150c9e0a9c0008013000e41bc876802900ca0ba426280eb01be03a4927801100d248346b6875b0342163c0398fab01465004006829d00422e642138b8c802b001c00a8001009a041200ac645000201d40824005802a001200bc0610366070468c4015836600ca009c00700021914009801501120a9c00b90b10cbe069c0df40178c8a197c20b8013002e0dec03e808b08f2000c85b839b00020114044829d010e057c03380590022008443b887500aa21f2009c417002500660be8794802701bc3228001020a0134009865f020a000c0bc851b0032191426284df01be011c039802300be018c3358051020d008e1538645058a068c8d880030c6630e44b48c45006201942418b37028a1454011406380c650943ca830112e9018e4ad842d17b9017e02f8b74809b1914858865f01be011a009c6450cbe01bc08281790a3600643228001098a137c06f804700e6018c009804d18d612443b2878d015501364b88c41189a052401886cd167d004e3228105008e0a9c162800302f2004c008803106da1e542f0804d1a3d004e00186450c66004401884e51bf64db4009945280c700043228105008e0a9c162800302f206d40088063172200c440984e526da2eca031c0010c6601dc038806280ef1e045c38b890062145c0118b0480eb011c06f85ad0cc1011e1538047236101c61b68f6d08ae1d043d483bc80df191432f8067854e191401381be80c726fc3ca89c080bf1e545cb405186da014202ec05d00bd018676481bb1a2d017e1c3838f1a4901760de81b3038234e202bc47f0bd5014e1b6805280ab11fc264922c80a70e1431e92cd214d014668f86170c3220e42bc404d8c2e186408394452435010e3258042809717444f0809e808f43641624043864642ba01ec00102e100de00087ec80630384003402d854a001a014c119000d008e17e8770803b0dac00840138cd2199459e4009a2863cba003c0090c96000400387c10646421c8de9249215e059c0398ea2800f00248ab82a70002007400993b901ae08540118fab25ba48cc0d0852d005243bc2ea851b056a1394289804700aa014407a941d000e03bc008837b095210742fe82d3102a4f344754029a772009e00094268047002400980012851004e004801d0ab20a9c03291570c9600040098fab004643bc15a817903161394913802700524d8427880730c5e1bc403a80570ac200c401680fc806319f43ad909b1bf500b6164812710f500a600482a70c96019400e85590026008c01390ef1f560004289800d0a6e1fec022843b002201a427183ae804f17548778fab0c862414821807920be15242dd8125002e01f435780288047004c004864b0002010c967807728720e6c157818e8027002400e8559054e192c00080130baa0ad4314818b058a086c06f80dd0046009c9b0802c804f002432582a70002156431482c501ba037c025858706aa009a016c1250095) (ReplayFast.packedGroup 4 0x137c002800100120a5c010804506fe4d84103400986c6001c8378003001a003c00a84df098a00040048457007e0dfc009908700ba0134015805713e5004e003863f000210d4034800b0bae41c4342841104750026003800520de000c00a800d001e00649ec84c5001201042394009800600046618cc11a42004c7708ed50012083493b86d5236d002600080091b82006c766843506fe08d42088670803703349b7401981ca001a00ac00d002a001c837800500220004028800309be131400d800b003a00645328c5d18ca40ec01a401d98fa321453586650aca0bfc04b40198002014423f801d00460064652402388fe48b4579401d94e648b453b400b800a0004003906f09be002a00dcb91173a291c00c8bac802b001c0018005000243b42d6801b000a001c8378011098a0092007c00f000d004e69081bb1da9003e0118037210d0016003906f01d6001c858863f00020014a318015000e18fc00287bb000600ec00e844500d6001c31f80050f760d8c0078003000237ec024805d13d64ac44f64005800e42c4876906f0c7e00cc15480050026085401e40058066001c876863f18ea42c48438e770086003c0008005134100ce0078007000600cc006803b003a11140038011000242c40068015003e2682019c007216241bc31f8032801f)) (q (ReplayFast.packedGroup 3 0x3c02f8005000243b42d6801909be005c29b4019811612848c14017800e000c048802d004d004e00480050002001c876906f0b5a017c001800f09be18fc034837f06f618ac15482b32306013c02e8045040d00260008003001201544d24009802200340048061000e0064843906f01d2017c001800f002e137c31f8005000242cc013804700260504044809520da0ff4103804f014a2774779401980c20024003906f0006003400790ed09be18fc00280010b5a03a415980190f82128417491fd23061cf200cc00720de000c26f863f000a017c8598013808e0504836832d0062090a004c00720de03ac003906f0006) (q (ReplayFast.packedGroup 1 0x18fc00280010b5a004400580090026006400b801b08e60eec9b0805d0e7a00ba00dc01b04c2201401c401b803e01741599420802f001c31f906f0006) (ReplayFast.packedGroup 0 0x14800720de03ac006805f0a2a001c8378003001e005487684df098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30653 : (runProg 6 (evenMask 217) (s30653,get4 s30653 0) p30653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30653 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u106 106),(R Z7822 u119 119),(R u1 Z5 1)⟩,⟨Z1067,(R Z5172 u114 114),Z1067,Z1067⟩,⟨Z1952,(R (R Z5694 u100 100) u114 114),Z1952,Z1952⟩,⟨(R (R Z2926 u119 119) u128 128),Z7016,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4469 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1219,(R Z5420 u27 27),Z1219,Z1219⟩,⟨(R u57 Z2089 57),Z5807,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7286 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R Z4922 u27 27) u78 78),Z620,Z620⟩,⟨(R u62 Z1516 62),(R Z5509 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2339,(R Z6762 u52 52),Z2339,Z2339⟩,⟨Z3530,(R Z7472 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5043 u78 78) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3760,Z7654,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4218,(R Z7840 u52 52),(R u1 Z39 1)⟩,⟨(R Z1100 u54 54),(R Z5215 u27 27),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1981 7),Z5723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z7176,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4508 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5440 u27 27),Z1235,Z1235⟩,⟨Z2210,(R Z5854 u114 114),Z2210,Z2210⟩,⟨Z3375,Z7332,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4957 u27 27) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),(R Z5527 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2430 127),Z6788,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3606,Z7495,Z3606,Z3606⟩⟩,⟨⟨Z958,(R (R Z5092 u27 27) u106 106),Z958,Z958⟩,⟨(R Z1816 u100 100),Z5630,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2697,Z6911,Z2697,Z2697⟩,⟨Z3823,(R Z7684 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4334 u27 27),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5241 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5758 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7225 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4596,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1389 u92 92),(R Z5462 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2240,Z6329,Z2240,Z2240⟩,⟨Z3441,Z7388,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4980 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5549 u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6813,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3653,Z7554,Z3653,Z3653⟩⟩,⟨⟨(R u28 Z984 28),Z5118,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1873,(R (R Z5657 u100 100) u114 114),Z1873,Z1873⟩,⟨Z2755,Z6941,Z2755,Z2755⟩,⟨Z3861,(R Z7721 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z268,(R Z4364 u27 27),Z268,Z268⟩,⟨Z1182,(R (R Z5271 u106 106) u114 114),Z1182,Z1182⟩,⟨Z2054,(R Z5779 u106 106),Z2054,Z2054⟩,⟨(R (R Z3121 u92 92) u122 122),Z7265,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4680 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,(R Z5483 u27 27),Z1464,Z1464⟩,⟨(R u76 Z2287 76),Z6718,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4998 u78 78) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5575 u114 114),Z1706,Z1706⟩,⟨Z2507,(R Z6837 u52 52),Z2507,Z2507⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩,⟨⟨(R Z1022 u92 92),(R Z5142 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1909,(R Z5675 u100 100),Z1909,Z1909⟩,⟨Z2831,(R Z6969 u52 52),Z2831,Z2831⟩,⟨(R (R Z4062 u27 27) u78 78),Z7798,(R (R Z4062 u27 27) u78 78),(R (R Z4062 u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4158,(R Z7828 u52 52),(R u1 Z14 1)⟩,⟨Z1074,(R Z5178 u114 114),Z1074,Z1074⟩,⟨Z1962,(R Z5699 u100 100),Z1962,Z1962⟩,⟨(R u57 Z2933 57),(R Z7021 u119 119),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4475 u100 100) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,(R (R Z5425 u27 27) u114 114),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z5814,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z7300,Z3328,Z3328⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z4926 u78 78),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1556,Z5513,Z1556,Z1556⟩,⟨(R Z2346 u125 125),Z6766,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,Z7476,Z3546,Z3546⟩⟩,⟨⟨(R u90 Z892 90),(R Z5052 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1787,(R Z5609 u106 106),Z1787,Z1787⟩,⟨Z2642,Z6874,Z2642,Z2642⟩,⟨Z3776,Z7663,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R Z7847 u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5223 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5738 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4562 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5445 u27 27) u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2220,(R Z5860 u114 114),Z2220,Z2220⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4963 u27 27) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1597 127),(R Z5532 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z6795,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨Z967,(R Z5097 u27 27),Z967,Z967⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R (R Z2713 u100 100) u114 114),Z6919,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3828,Z7705,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4342 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,(R Z5763 u106 106),Z2032,Z2032⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7237 u119 119),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z493,Z4616,Z493,Z493⟩,⟨(R u28 Z1412 28),(R (R (R Z5467 u27 27) u106 106) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2244,(R Z6527 u52 52),Z2244,Z2244⟩,⟨Z3447,Z7398,Z3447,Z3447⟩⟩,⟨⟨Z774,(R (R Z4985 u78 78) u114 114),Z774,Z774⟩,⟨(R u1 Z1663 1),Z5556,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6821,Z2481,Z2481⟩,⟨Z3665,(R Z7576 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z1000,Z5124,Z1000,Z1000⟩,⟨Z1888,(R Z5661 u100 100),Z1888,Z1888⟩,⟨(R Z2770 u125 125),Z6947,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3868,(R Z7728 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4400 u114 114),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1197,(R Z5279 u114 114),Z1197,Z1197⟩,⟨Z2064,(R Z5786 u106 106),Z2064,Z2064⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4712,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1472,(R Z5490 u27 27),Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z6726,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3498,Z7455,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5014 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5582,Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6851,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3715,Z7620,Z3715,Z3715⟩⟩,⟨⟨Z1038,(R Z5150 u106 106),Z1038,Z1038⟩,⟨Z1920,(R Z5680 u100 100),Z1920,Z1920⟩,⟨(R Z2850 u63 63),Z6978,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R Z4082 u78 78) u106 106),Z7804,(R (R Z4082 u78 78) u106 106),(R (R Z4082 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u114 114),(R (R Z7832 u52 52) u119 119),(R u1 Z18 1)⟩,⟨Z1078,Z5185,Z1078,Z1078⟩,⟨Z1968,(R Z5705 u100 100),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z7026 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4486 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1227,(R Z5432 u27 27),Z1227,Z1227⟩,⟨(R (R Z2159 u10 10) u46 46),Z5833,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨Z3341,Z7307,Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4933 u78 78),Z654,Z654⟩,⟨(R (R Z1579 u27 27) u63 63),Z5517,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u126 Z2388 126),Z6775,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3582,Z7480,Z3582,Z3582⟩⟩,⟨⟨(R Z938 u27 27),(R Z5063 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1791,(R Z5614 u106 106),Z1791,Z1791⟩,⟨Z2655,(R Z6880 u119 119),Z2655,Z2655⟩,⟨Z3783,(R Z7671 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4318 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,Z5230,Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7197,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4572 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z5449 u27 27) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6007,Z2230,Z2230⟩,⟨Z3388,Z7377,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R Z4968 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u28 Z1611 28),Z5540,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u127 Z2443 127),Z6801,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3620,Z7518,Z3620,Z3620⟩⟩,⟨⟨Z971,Z5102,Z971,Z971⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R Z2717 u100 100),Z6928,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3833,Z7712,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4350 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5250 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R (R Z5768 u106 106) u114 114),Z2042,Z2042⟩,⟨(R u121 Z3060 121),Z7242,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4644,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),(R (R Z5471 u27 27) u106 106),(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28)⟩,⟨Z2250,Z6615,Z2250,Z2250⟩,⟨Z3456,Z7415,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z790 76),(R Z4989 u78 78),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6825,Z2491,Z2491⟩,⟨Z3682,(R Z7586 u52 52),Z3682,Z3682⟩⟩,⟨⟨Z1008,(R Z5129 u100 100),Z1008,Z1008⟩,⟨Z1896,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1896,Z1896⟩,⟨(R u126 Z2807 126),Z6954,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3876,Z7771,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4416,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R Z5299 u114 114),Z1206,Z1206⟩,⟨Z2076,Z5797,Z2076,Z2076⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7274,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4906 u27 27) u78 78),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5495 u27 27) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2322,Z6750,Z2322,Z2322⟩,⟨Z3505,Z7462,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5018 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1731,(R Z5589 u100 100),Z1731,Z1731⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3735,(R Z7625 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z1047,(R Z5155 u106 106),Z1047,Z1047⟩,⟨Z1924,(R Z5684 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6987,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4110 u78 78),(R Z7811 u119 119),(R Z4110 u78 78),(R Z4110 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4182,(R Z7836 u119 119),(R u65 Z33 65)⟩,⟨Z1084,(R Z5209 u27 27),Z1084,Z1084⟩,⟨Z1974,(R Z5713 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2943 57),(R Z7030 u119 119),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z334,(R (R Z4491 u100 100) u114 114),Z334,Z334⟩,⟨Z1231,(R Z5436 u27 27),Z1231,Z1231⟩,⟨Z2194,Z5845,Z2194,Z2194⟩,⟨Z3355,Z7324,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R (R Z4953 u27 27) u78 78),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R u127 Z1583 127),(R Z5523 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2403,Z6780,Z2403,Z2403⟩,⟨Z3589,Z7489,Z3589,Z3589⟩⟩,⟨⟨Z945,(R Z5088 u27 27),Z945,Z945⟩,⟨Z1808,(R Z5619 u114 114),Z1808,Z1808⟩,⟨(R Z2662 u119 119),Z6902,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3803,(R Z7676 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4324 u27 27) u100 100),Z141,Z141⟩,⟨(R Z1124 u94 94),(R Z5235 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5754 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z7214 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4584 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R (R Z5454 u27 27) u106 106),Z1379,Z1379⟩,⟨Z2236,Z6087,Z2236,Z2236⟩,⟨Z3425,Z7383,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4975 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1623 28),(R (R Z5545 u106 106) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2454,Z6807,Z2454,Z2454⟩,⟨Z3645,Z7546,Z3645,Z3645⟩⟩,⟨⟨Z976,Z5112,Z976,Z976⟩,⟨(R Z1839 u52 52),(R (R Z5653 u100 100) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2740 u54 54),Z6934,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3854,(R Z7717 u119 119),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4358 u27 27),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5254 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2049,(R Z5772 u106 106),Z2049,Z2049⟩,⟨Z3105,(R Z7247 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z545 u73 73),Z4660,(R Z545 u73 73),(R Z545 u73 73)⟩,⟨Z1450,(R Z5476 u27 27),Z1450,Z1450⟩,⟨Z2259,(R Z6695 u52 52),Z2259,Z2259⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4994 u78 78) u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z6832,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3692,Z7607,Z3692,Z3692⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5134 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1902,(R (R Z5670 u100 100) u106 106),Z1902,Z1902⟩,⟨(R Z2821 u114 114),Z6959,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3881,Z7782,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4442,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5308,Z1212,Z1212⟩,⟨(R Z2081 u100 100),(R Z5802 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7280,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,(R Z4914 u78 78),Z609,Z609⟩,⟨(R u62 Z1504 62),(R Z5501 u27 27),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2330,Z6757,Z2330,Z2330⟩,⟨Z3521,(R Z7467 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z5025 u78 78),Z864,Z864⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5593 u100 100),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R Z2585 u54 54),Z6864,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3754,Z7636,Z3754,Z3754⟩⟩,⟨⟨Z1054,Z5162,Z1054,Z1054⟩,⟨Z1937,(R Z5689 u100 100),Z1937,Z1937⟩,⟨Z2917,Z7009,Z2917,Z2917⟩,⟨Z4134,(R (R Z7817 u52 52) u119 119),Z4134,Z4134⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u106 106),Z7823,(R u1 Z6 1)⟩,⟨Z1070,Z5174,Z1070,Z1070⟩,⟨Z1953,(R (R Z5695 u100 100) u114 114),Z1953,Z1953⟩,⟨(R (R Z2928 u119 119) u128 128),Z7017,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4471 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1220,(R (R Z5421 u27 27) u106 106),Z1220,Z1220⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z7288 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4923 u78 78),Z621,Z621⟩,⟨(R u62 Z1520 62),Z5510,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2342 u125 125),(R Z6763 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,(R Z7473 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5044 u78 78) u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1771,(R Z5602 u114 114),Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z6870,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,Z7660,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4226,Z7843,(R u1 Z41 1)⟩,⟨(R Z1101 u54 54),(R (R Z5216 u27 27) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7182,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R Z5441 u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,(R Z5855 u114 114),Z2212,Z2212⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4959 u27 27) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),(R Z5528 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2431,(R Z6792 u119 119),Z2431,Z2431⟩,⟨Z3608,Z7496,Z3608,Z3608⟩⟩,⟨⟨Z961,(R Z5093 u27 27),Z961,Z961⟩,⟨Z1817,(R Z5632 u114 114),Z1817,Z1817⟩,⟨Z2699,Z6912,Z2699,Z2699⟩,⟨Z3824,(R Z7685 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4336 u27 27),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1135 7),Z5242,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u119 119),(R Z5759 u106 106),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u121 Z3047 121),(R Z7226 u119 119),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,(R Z4600 u114 114),Z386,Z386⟩,⟨(R Z1390 u92 92),(R (R Z5464 u27 27) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,Z6331,Z2241,Z2241⟩,⟨Z3443,(R Z7390 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4981 u78 78) u106 106),Z758,Z758⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5551,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6814,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3656,(R Z7560 u119 119),Z3656,Z3656⟩⟩,⟨⟨(R u28 Z987 28),Z5119,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1876,(R Z5658 u100 100),Z1876,Z1876⟩,⟨(R (R Z2766 u119 119) u125 125),Z6942,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,⟨Z3862,(R Z7722 u119 119),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z269,(R Z4374 u100 100),Z269,Z269⟩,⟨Z1191,(R Z5273 u106 106),Z1191,Z1191⟩,⟨Z2055,(R Z5781 u106 106),Z2055,Z2055⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7266,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4682 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1469,(R Z5486 u27 27),Z1469,Z1469⟩,⟨(R (R Z2289 u100 100) u106 106),Z6723,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3491,Z7440,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5000 u78 78) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z7614,Z3710,Z3710⟩⟩,⟨⟨Z1023,Z5145,Z1023,Z1023⟩,⟨Z1911,(R Z5676 u100 100),Z1911,Z1911⟩,⟨Z2832,Z6974,Z2832,Z2832⟩,⟨(R (R Z4064 u27 27) u78 78),Z7799,(R (R Z4064 u27 27) u78 78),(R (R Z4064 u27 27) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4162,(R Z7829 u119 119),(R u1 Z15 1)⟩,⟨Z1075,(R Z5180 u114 114),Z1075,Z1075⟩,⟨Z1963,(R Z5700 u100 100),Z1963,Z1963⟩,⟨(R u57 Z2935 57),Z7022,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4476 u100 100) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R Z5427 u27 27),Z1224,Z1224⟩,⟨(R (R Z2131 u73 73) u106 106),Z5821,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z3331,Z7301,Z3331,Z3331⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z4927 u78 78) u106 106),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R Z1574 u27 27),Z5514,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2347 u125 125),Z6767,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z7477 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z895 90),Z5059,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1788,(R Z5610 u106 106),Z1788,Z1788⟩,⟨Z2643,(R Z6876 u52 52),Z2643,Z2643⟩,⟨Z3778,(R Z7665 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R (R Z7851 u52 52) u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5225 u106 106),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5740 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7194,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4564 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5446 u27 27) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2222,Z5864,Z2222,Z2222⟩,⟨Z3384,Z7371,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4964 u27 27) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1598 127),Z5534,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2438,Z6798,Z2438,Z2438⟩,⟨Z3615,Z7508,Z3615,Z3615⟩⟩,⟨⟨Z968,(R Z5098 u27 27),Z968,Z968⟩,⟨Z1823,(R Z5638 u114 114),Z1823,Z1823⟩,⟨(R Z2714 u114 114),Z6920,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3829,Z7706,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4344 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5247 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,(R Z5764 u106 106),Z2033,Z2033⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7239,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4622,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),(R (R Z5468 u27 27) u106 106),(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28)⟩,⟨Z2245,Z6603,Z2245,Z2245⟩,⟨Z3449,Z7405,Z3449,Z3449⟩⟩,⟨⟨(R Z779 u12 12),(R Z4986 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5557,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6822,Z2482,Z2482⟩,⟨Z3670,Z7580,Z3670,Z3670⟩⟩,⟨⟨Z1002,Z5125,Z1002,Z1002⟩,⟨Z1893,(R (R Z5663 u100 100) u106 106),Z1893,Z1893⟩,⟨(R (R Z2771 u119 119) u125 125),Z6951,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3873,(R Z7729 u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z4408,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1200,Z5282,Z1200,Z1200⟩,⟨Z2070,Z5793,Z2070,Z2070⟩,⟨(R u62 Z3183 62),(R Z7271 u119 119),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4716,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1484,(R Z5491 u27 27),Z1484,Z1484⟩,⟨(R Z2318 u46 46),(R Z6730 u119 119),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3500,Z7456,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5015 u78 78) u106 106) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5584,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R Z7621 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z1041,(R (R Z5151 u106 106) u114 114),Z1041,Z1041⟩,⟨Z1921,(R (R Z5681 u100 100) u114 114),Z1921,Z1921⟩,⟨(R Z2851 u63 63),(R Z6980 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4086 u78 78),(R Z7806 u52 52),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4170,Z7833,(R u65 Z27 65)⟩,⟨Z1079,Z5187,Z1079,Z1079⟩,⟨Z1971,(R Z5710 u106 106),Z1971,Z1971⟩,⟨(R u57 Z2940 57),Z7027,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4488 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R (R Z5433 u27 27) u106 106),Z1228,Z1228⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5839 u114 114),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨Z3351,Z7314,Z3351,Z3351⟩⟩,⟨⟨Z655,(R Z4934 u78 78),Z655,Z655⟩,⟨Z1580,Z5519,Z1580,Z1580⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6777 u52 52),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3583,(R Z7482 u119 119),Z3583,Z3583⟩⟩,⟨⟨Z940,Z5064,Z940,Z940⟩,⟨Z1802,(R Z5615 u106 106),Z1802,Z1802⟩,⟨Z2659,(R Z6881 u52 52),Z2659,Z2659⟩,⟨Z3784,(R Z7672 u119 119),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4320 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5231,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7198,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4576 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5450 u27 27) u100 100),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2232,Z6077,Z2232,Z2232⟩,⟨Z3390,Z7378,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4969 u78 78) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u28 Z1612 28),(R Z5542 u106 106),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u127 Z2444 127),(R Z6804 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3635,(R Z7520 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u28 Z972 28),(R Z5103 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1831,Z5647,Z1831,Z1831⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6930 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3835,Z7713,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4352 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5251 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z5769 u106 106),Z2044,Z2044⟩,⟨Z3071,Z7243,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z525 76),(R Z4650 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5473 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2253,(R Z6623 u52 52),Z2253,Z2253⟩,⟨Z3458,Z7417,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4991 u78 78) u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1694 65),Z5564,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z6827 u52 52),Z2495,Z2495⟩,⟨Z3689,Z7599,Z3689,Z3689⟩⟩,⟨⟨Z1009,(R Z5130 u100 100),Z1009,Z1009⟩,⟨Z1898,(R (R Z5667 u100 100) u106 106),Z1898,Z1898⟩,⟨(R u126 Z2812 126),Z6955,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3877,(R Z7774 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4424 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1207,(R Z5300 u114 114),Z1207,Z1207⟩,⟨(R Z2077 u100 100),Z5798,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 Z3256 127),(R Z7277 u119 119),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z602,(R Z4907 u78 78),Z602,Z602⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5496 u27 27) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2323,Z6751,Z2323,Z2323⟩,⟨Z3506,Z7463,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5019 u78 78) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,(R Z5590 u100 100),Z1732,Z1732⟩,⟨(R Z2556 u114 114),Z6859,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3737,(R Z7628 u52 52),Z3737,Z3737⟩⟩,⟨⟨Z1049,Z5158,Z1049,Z1049⟩,⟨Z1925,(R Z5685 u100 100),Z1925,Z1925⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6988,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4114 u78 78),(R Z7813 u52 52),(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4184,Z7837,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1087,(R (R Z5210 u27 27) u100 100),Z1087,Z1087⟩,⟨Z1975,(R Z5714 u106 106),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7032 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4492 u100 100) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,(R (R Z5437 u27 27) u114 114),Z1232,Z1232⟩,⟨Z2196,Z5848,Z2196,Z2196⟩,⟨Z3357,Z7326,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4954 u27 27) u78 78) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R Z5524 u100 100),Z1584,Z1584⟩,⟨(R Z2426 u63 63),Z6785,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3593,Z7490,Z3593,Z3593⟩⟩,⟨⟨Z948,(R Z5089 u27 27),Z948,Z948⟩,⟨(R Z1813 u100 100),Z5620,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2663,Z6906,Z2663,Z2663⟩,⟨Z3805,(R Z7677 u119 119),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4328 u27 27),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),Z5236,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5755 u106 106) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z7215,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4590,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z5457 u27 27),Z1384,Z1384⟩,⟨Z2237,Z6219,Z2237,Z2237⟩,⟨Z3427,Z7384,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4976 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1630 u64 64),(R Z5546 u106 106),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2461,Z6810,Z2461,Z2461⟩,⟨Z3647,Z7547,Z3647,Z3647⟩⟩,⟨⟨(R u28 Z978 28),Z5113,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1842 u52 52),(R Z5654 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2741 u54 54),Z6935,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3858,Z7718,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z261,(R Z4360 u27 27),Z261,Z261⟩,⟨(R u71 Z1167 71),(R Z5256 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,(R (R Z5775 u106 106) u114 114),Z2050,Z2050⟩,⟨(R (R Z3118 u122 122) u128 128),Z7259,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4666,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1453,(R Z5477 u27 27),Z1453,Z1453⟩,⟨Z2274,Z6714,Z2274,Z2274⟩,⟨Z3472,Z7436,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4995 u78 78) u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),(R Z5572 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z6833,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3694,Z7608,Z3694,Z3694⟩⟩,⟨⟨(R Z1018 u92 92),(R Z5136 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1903,(R Z5672 u100 100),Z1903,Z1903⟩,⟨Z2826,Z6963,Z2826,Z2826⟩,⟨(R Z3914 u27 27),Z7783,(R Z3914 u27 27),(R Z3914 u27 27)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4448 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1213,Z5310,Z1213,Z1213⟩,⟨(R Z2082 u100 100),(R Z5803 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7282 u119 119),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z611,(R Z4917 u78 78),Z611,Z611⟩,⟨(R u62 Z1509 62),(R Z5503 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2332,Z6758,Z2332,Z2332⟩,⟨Z3522,Z7468,Z3522,Z3522⟩⟩,⟨⟨Z868,(R Z5026 u78 78),Z868,Z868⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R Z5594 u100 100),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6865,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩,⟨⟨Z1056,Z5163,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5690 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2920,Z7010,Z2920,Z2920⟩,⟨(R Z4142 u100 100),Z7818,(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4154,(R Z7825 u52 52),(R u1 Z11 1)⟩,⟨Z1072,Z5175,Z1072,Z1072⟩,⟨Z1954,(R (R Z5696 u100 100) u114 114),Z1954,Z1954⟩,⟨(R (R Z2929 u119 119) u128 128),Z7018,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4473 u100 100) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1221,(R Z5423 u27 27),Z1221,Z1221⟩,⟨(R u121 Z2121 121),Z5811,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3323,(R Z7289 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z623,(R Z4924 u78 78),Z623,Z623⟩,⟨Z1553,(R Z5511 u106 106),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6764,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,Z7474,Z3534,Z3534⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z5045 u78 78) u114 114),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1773,Z5606,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z6872 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7661,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R Z7844 u52 52),(R u1 Z42 1)⟩,⟨(R Z1102 u54 54),(R Z5220 u27 27),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1986 7),(R Z5732 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7183,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R Z5443 u27 27) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,(R Z5857 u114 114),Z2216,Z2216⟩,⟨Z3378,Z7346,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4960 u27 27) u78 78) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),(R Z5529 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),Z6793,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3609,(R Z7499 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z964,(R Z5095 u27 27),Z964,Z964⟩,⟨Z1819,Z5633,Z1819,Z1819⟩,⟨Z2701,(R Z6915 u52 52),Z2701,Z2701⟩,⟨Z3825,Z7699,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4338 u27 27),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u7 Z1137 7),Z5243,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5761 u106 106),Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7227,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4604,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),(R (R Z5465 u27 27) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2242,Z6469,Z2242,Z2242⟩,⟨Z3445,(R Z7393 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z772,(R Z4982 u78 78),Z772,Z772⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5552,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6816 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3661,(R Z7562 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z997,Z5120,Z997,Z997⟩,⟨Z1879,(R Z5659 u100 100),Z1879,Z1879⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z6945 u119 119),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,⟨Z3863,(R Z7725 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z270,(R Z4382 u106 106),Z270,Z270⟩,⟨Z1193,(R Z5274 u106 106),Z1193,Z1193⟩,⟨Z2058,(R Z5783 u106 106),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7267,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4686 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1470,(R (R Z5488 u27 27) u114 114),Z1470,Z1470⟩,⟨Z2295,Z6724,Z2295,Z2295⟩,⟨Z3493,(R Z7443 u119 119),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z823 1),(R Z5008 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z5579,Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z6849,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7618,Z3712,Z3712⟩⟩,⟨⟨Z1030,Z5146,Z1030,Z1030⟩,⟨Z1914,(R Z5677 u100 100),Z1914,Z1914⟩,⟨Z2848,Z6976,Z2848,Z2848⟩,⟨(R (R Z4074 u78 78) u100 100),(R Z7801 u52 52),(R (R Z4074 u78 78) u100 100),(R (R Z4074 u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4164,(R Z7830 u52 52),(R u1 Z16 1)⟩,⟨Z1076,(R Z5181 u114 114),Z1076,Z1076⟩,⟨Z1965,(R Z5702 u100 100),Z1965,Z1965⟩,⟨(R u57 Z2936 57),Z7023,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1225,(R Z5429 u27 27),Z1225,Z1225⟩,⟨Z2138,(R Z5826 u114 114),Z2138,Z2138⟩,⟨Z3335,Z7302,Z3335,Z3335⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R Z4928 u78 78),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R Z1577 u63 63),(R Z5515 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),Z6773,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R Z7478 u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z901 90),Z5060,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1789,(R (R Z5611 u106 106) u114 114),Z1789,Z1789⟩,⟨Z2647,(R Z6877 u119 119),Z2647,Z2647⟩,⟨Z3780,Z7667,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4314 u27 27),(R (R Z7852 u52 52) u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,Z5228,Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z5741 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4568 u106 106) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5447 u27 27) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z5999,Z2223,Z2223⟩,⟨Z3385,Z7373,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R Z4966 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,(R Z5536 u114 114),Z1600,Z1600⟩,⟨(R u127 Z2439 127),Z6799,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3616,(R Z7510 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z969,(R Z5099 u27 27),Z969,Z969⟩,⟨Z1825,(R Z5640 u114 114),Z1825,Z1825⟩,⟨(R (R Z2715 u100 100) u114 114),Z6923,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3830,Z7707,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4346 u27 27) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5248 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2038,(R Z5765 u106 106),Z2038,Z2038⟩,⟨(R u121 Z3058 121),Z7240,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4628 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R (R Z1416 u26 26) u27 27) 28),(R (R Z5469 u27 27) u106 106),(R u28 (R (R Z1416 u26 26) u27 27) 28),(R u28 (R (R Z1416 u26 26) u27 27) 28)⟩,⟨Z2247,Z6609,Z2247,Z2247⟩,⟨Z3452,Z7406,Z3452,Z3452⟩⟩,⟨⟨(R Z780 u12 12),(R Z4987 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),Z5559,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6823,Z2485,Z2485⟩,⟨Z3675,Z7582,Z3675,Z3675⟩⟩,⟨⟨Z1003,(R Z5127 u100 100),Z1003,Z1003⟩,⟨Z1894,(R (R Z5664 u100 100) u106 106),Z1894,Z1894⟩,⟨(R u126 Z2800 126),Z6952,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3874,Z7769,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z297 u78 78),Z4413,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1202,Z5294,Z1202,Z1202⟩,⟨Z2071,Z5794,Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7272,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4724,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1485,(R Z5492 u27 27),Z1485,Z1485⟩,⟨(R Z2319 u46 46),Z6748,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3501,Z7457,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5016 u78 78) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5587 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R Z7622 u119 119),Z3718,Z3718⟩⟩,⟨⟨Z1044,(R Z5153 u106 106),Z1044,Z1044⟩,⟨Z1922,(R Z5682 u100 100),Z1922,Z1922⟩,⟨Z2878,Z6985,Z2878,Z2878⟩,⟨(R Z4094 u78 78),Z7808,(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4176,Z7834,(R u65 Z29 65)⟩,⟨Z1081,Z5188,Z1081,Z1081⟩,⟨Z1972,(R (R Z5711 u106 106) u114 114),Z1972,Z1972⟩,⟨(R u57 Z2941 57),Z7028,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4489 u100 100) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1229,(R Z5434 u27 27),Z1229,Z1229⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z5841 u114 114),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3352,(R Z7319 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4935 u78 78),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨Z1581,(R Z5521 u100 100),Z1581,Z1581⟩,⟨Z2401,(R Z6778 u119 119),Z2401,Z2401⟩,⟨Z3585,(R Z7484 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R Z942 u27 27),Z5069,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1803,Z5617,Z1803,Z1803⟩,⟨(R Z2660 u119 119),(R Z6882 u119 119),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3789,Z7673,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4321 u27 27) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5232,Z1121,Z1121⟩,⟨Z1998,Z5750,Z1998,Z1998⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7200 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4578 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R Z5451 u27 27) u100 100),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2233,Z6079,Z2233,Z2233⟩,⟨Z3422,(R Z7381 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z4970 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z5543 u106 106),Z1614,Z1614⟩,⟨(R u127 Z2446 127),(R Z6805 u119 119),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3642,Z7533,Z3642,Z3642⟩⟩,⟨⟨Z973,Z5108,Z973,Z973⟩,⟨Z1833,Z5648,Z1833,Z1833⟩,⟨Z2719,Z6932,Z2719,Z2719⟩,⟨Z3837,Z7714,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4354 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5252 u100 100) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2046,(R Z5770 u106 106),Z2046,Z2046⟩,⟨(R u28 Z3081 28),Z7244,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4652 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R Z5474 u27 27),(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z2254,Z6659,Z2254,Z2254⟩,⟨Z3469,Z7418,Z3469,Z3469⟩⟩,⟨⟨Z794,(R (R (R Z4992 u78 78) u100 100) u106 106),Z794,Z794⟩,⟨(R u65 Z1695 65),(R Z5566 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z6828 u119 119),Z2498,Z2498⟩,⟨Z3690,Z7605,Z3690,Z3690⟩⟩,⟨⟨Z1012,(R Z5131 u100 100),Z1012,Z1012⟩,⟨Z1899,(R (R Z5668 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u126 Z2813 126),(R Z6957 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3878,Z7776,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4432 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1209,(R Z5301 u114 114),Z1209,Z1209⟩,⟨(R Z2078 u100 100),Z5799,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7278,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z605,(R Z4908 u78 78),Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5497 u27 27) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨Z3517,Z7464,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z5022 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5591 u100 100),Z1734,Z1734⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6861 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3738,(R (R Z7632 u52 52) u119 119),Z3738,Z3738⟩⟩,⟨⟨Z1051,(R Z5159 u114 114),Z1051,Z1051⟩,⟨Z1928,(R (R Z5687 u100 100) u114 114),Z1928,Z1928⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6990 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4116 u78 78),(R Z7814 u119 119),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4196 u27 27),(R Z7838 u52 52),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z5212 u27 27) u106 106),Z1088,Z1088⟩,⟨Z1976,(R Z5715 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2946 57),(R Z7033 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4494 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1233,(R Z5438 u27 27),Z1233,Z1233⟩,⟨Z2198,Z5850,Z2198,Z2198⟩,⟨Z3372,Z7327,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4955 u27 27) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),(R Z5525 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2428,Z6786,Z2428,Z2428⟩,⟨Z3595,Z7493,Z3595,Z3595⟩⟩,⟨⟨Z950,(R (R Z5090 u27 27) u100 100),Z950,Z950⟩,⟨(R Z1814 u100 100),Z5622,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2664 u119 119),Z6909,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3806,(R Z7680 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4330 u27 27) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u94 94),(R Z5237 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5756 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z7221,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4594,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1386,(R (R Z5458 u27 27) u114 114),Z1386,Z1386⟩,⟨Z2238,Z6245,Z2238,Z2238⟩,⟨Z3428,(R Z7386 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z4977 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5547 u106 106),Z1640,Z1640⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,⟨Z3649,(R Z7551 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u28 Z981 28),(R Z5115 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1844 u52 52),(R Z5655 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2744 u54 54),Z6939,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3859,Z7719,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z264,(R Z4361 u27 27),Z264,Z264⟩,⟨(R u71 Z1169 71),(R Z5268 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R (R Z5776 u106 106) u114 114),Z2052,Z2052⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7260,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4668,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1455,(R Z5478 u27 27),Z1455,Z1455⟩,⟨(R u76 Z2275 76),Z6715,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3473,Z7437,Z3473,Z3473⟩⟩,⟨⟨Z804,(R (R (R Z4996 u78 78) u100 100) u114 114),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5573 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z6834,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3696,(R Z7610 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R Z1020 u92 92),(R Z5138 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1905,(R Z5673 u100 100),Z1905,Z1905⟩,⟨Z2828,Z6965,Z2828,Z2828⟩,⟨(R Z4050 u78 78),(R Z7792 u52 52),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4456,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1215,(R Z5418 u27 27),Z1215,Z1215⟩,⟨Z2083,(R Z5804 u114 114),Z2083,Z2083⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7283,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z615,(R Z4918 u78 78),Z615,Z615⟩,⟨(R u62 Z1510 62),(R Z5504 u27 27),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3524,Z7469,Z3524,Z3524⟩⟩,⟨⟨Z877,(R Z5027 u78 78),Z877,Z877⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R Z5595 u100 100),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨Z2613,(R Z6867 u52 52),Z2613,Z2613⟩,⟨Z3758,Z7639,Z3758,Z3758⟩⟩,⟨⟨Z1058,Z5168,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5691 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2923,Z7012,Z2923,Z2923⟩,⟨Z4146,Z7819,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4156,(R Z7826 u119 119),(R u1 Z12 1)⟩,⟨Z1073,Z5176,Z1073,Z1073⟩,⟨Z1961,(R Z5698 u100 100),Z1961,Z1961⟩,⟨(R Z2930 u128 128),(R Z7020 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4474 u100 100) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5424 u27 27),Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z5812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z7294,Z3326,Z3326⟩⟩,⟨⟨Z625,(R (R Z4925 u78 78) u100 100),Z625,Z625⟩,⟨Z1555,Z5512,Z1555,Z1555⟩,⟨(R Z2345 u125 125),Z6765,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7475,Z3545,Z3545⟩⟩,⟨⟨Z891,(R Z5049 u78 78),Z891,Z891⟩,⟨Z1777,(R Z5608 u106 106),Z1777,Z1777⟩,⟨(R Z2637 u52 52),(R Z6873 u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7662,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4242,(R Z7845 u119 119),(R u1 Z45 1)⟩,⟨Z1103,Z5222,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7189,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4556 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5444 u27 27) u100 100) u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2217,(R Z5858 u114 114),Z2217,Z2217⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4962 u27 27) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),(R Z5530 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),Z6794,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3610,(R Z7500 u119 119),Z3610,Z3610⟩⟩,⟨⟨Z966,(R (R Z5096 u27 27) u114 114),Z966,Z966⟩,⟨Z1820,Z5634,Z1820,Z1820⟩,⟨Z2710,(R Z6916 u119 119),Z2710,Z2710⟩,⟨Z3827,Z7701,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R Z4340 u27 27),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2031,(R (R Z5762 u106 106) u114 114),Z2031,Z2031⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7232,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4614,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u92 92),(R (R Z5466 u27 27) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,Z6471,Z2243,Z2243⟩,⟨Z3446,(R Z7396 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z773,(R Z4984 u78 78),Z773,Z773⟩,⟨Z1659,(R Z5553 u114 114),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6817 u119 119),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,Z7572,Z3663,Z3663⟩⟩,⟨⟨Z999,Z5122,Z999,Z999⟩,⟨Z1885,(R Z5660 u100 100),Z1885,Z1885⟩,⟨(R (R Z2769 u119 119) u125 125),Z6946,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,⟨Z3866,(R Z7726 u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z289,Z4392,Z289,Z289⟩,⟨Z1195,(R Z5275 u106 106),Z1195,Z1195⟩,⟨Z2059,(R Z5784 u106 106),Z2059,Z2059⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7268,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R Z4688 u114 114),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨Z1471,(R Z5489 u27 27),Z1471,Z1471⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3495,Z7454,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R Z5010 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,Z5581,Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z6850,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7619,Z3713,Z3713⟩⟩,⟨⟨Z1032,(R Z5148 u106 106),Z1032,Z1032⟩,⟨Z1919,(R Z5678 u100 100),Z1919,Z1919⟩,⟨(R Z2849 u63 63),Z6977,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R (R Z4076 u78 78) u100 100),Z7803,(R (R Z4076 u78 78) u100 100),(R (R Z4076 u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4166 u114 114),(R Z7831 u119 119),(R u1 Z17 1)⟩,⟨Z1077,Z5183,Z1077,Z1077⟩,⟨Z1966,(R Z5703 u100 100),Z1966,Z1966⟩,⟨(R u57 Z2938 57),(R Z7025 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4484 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1226,(R (R Z5431 u27 27) u100 100),Z1226,Z1226⟩,⟨(R Z2157 u46 46),Z5830,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z7303,Z3337,Z3337⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z4931 u78 78) u114 114),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5516,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u126 Z2382 126),Z6774,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3581,Z7479,Z3581,Z3581⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z5061 u100 100),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z1790,(R Z5612 u106 106),Z1790,Z1790⟩,⟨Z2649,(R Z6879 u52 52),Z2649,Z2649⟩,⟨Z3782,Z7668,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4316 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5229 u114 114),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7196,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4570 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5448 u27 27) u100 100) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6005,Z2226,Z2226⟩,⟨Z3386,(R Z7375 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4967 u78 78) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z5539,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6800,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3619,Z7516,Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z5100 u27 27),Z970,Z970⟩,⟨Z1827,(R Z5641 u114 114),Z1827,Z1827⟩,⟨(R (R Z2716 u100 100) u114 114),Z6926,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3831,Z7708,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4348 u27 27) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5249 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z5766 u106 106),Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7241,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4638,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R (R Z5470 u27 27) u106 106),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1417 u12 12) u26 26) u27 27) 28)⟩,⟨Z2248,Z6611,Z2248,Z2248⟩,⟨Z3454,Z7411,Z3454,Z3454⟩⟩,⟨⟨(R Z783 u12 12),(R Z4988 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5560 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6824,Z2489,Z2489⟩,⟨Z3677,Z7584,Z3677,Z3677⟩⟩,⟨⟨Z1006,(R (R Z5128 u100 100) u106 106),Z1006,Z1006⟩,⟨Z1895,(R (R Z5665 u100 100) u106 106),Z1895,Z1895⟩,⟨(R u126 Z2806 126),Z6953,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3875,Z7770,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4414,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1203,(R Z5298 u114 114),Z1203,Z1203⟩,⟨Z2072,(R Z5796 u114 114),Z2072,Z2072⟩,⟨(R u126 Z3207 126),Z7273,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4904 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1487,(R (R Z5494 u27 27) u114 114),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6749,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3503,Z7461,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5017 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5588 u100 100) u106 106),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6857,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3733,Z7623,Z3733,Z3733⟩⟩,⟨⟨Z1046,(R Z5154 u106 106),Z1046,Z1046⟩,⟨Z1923,(R Z5683 u100 100),Z1923,Z1923⟩,⟨Z2888,Z6986,Z2888,Z2888⟩,⟨(R (R Z4100 u78 78) u114 114),(R Z7810 u52 52),(R (R Z4100 u78 78) u114 114),(R (R Z4100 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4178,(R Z7835 u52 52),(R u65 Z30 65)⟩,⟨Z1082,Z5190,Z1082,Z1082⟩,⟨Z1973,(R Z5712 u106 106),Z1973,Z1973⟩,⟨(R u57 Z2942 57),(R Z7029 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4490 u100 100) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1230,(R Z5435 u27 27),Z1230,Z1230⟩,⟨Z2189,Z5843,Z2189,Z2189⟩,⟨Z3353,Z7320,Z3353,Z3353⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4952 u27 27) u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1582,(R (R Z5522 u100 100) u106 106),Z1582,Z1582⟩,⟨Z2402,Z6779,Z2402,Z2402⟩,⟨Z3586,(R Z7485 u119 119),Z3586,Z3586⟩⟩,⟨⟨(R Z943 u27 27),Z5071,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1805,Z5618,Z1805,Z1805⟩,⟨(R Z2661 u119 119),(R (R Z6883 u52 52) u119 119),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3801,Z7674,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4322 u27 27) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5233,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5753 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7209,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4582 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1378,(R (R Z5452 u27 27) u100 100),Z1378,Z1378⟩,⟨Z2235,Z6085,Z2235,Z2235⟩,⟨Z3424,(R Z7382 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4973 u78 78) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1618 28),(R Z5544 u106 106),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2449,Z6806,Z2449,Z2449⟩,⟨Z3644,Z7540,Z3644,Z3644⟩⟩,⟨⟨(R u28 Z975 28),Z5111,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,Z5650,Z1836,Z1836⟩,⟨Z2735,Z6933,Z2735,Z2735⟩,⟨Z3839,(R Z7716 u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5253 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z5771 u106 106),Z2047,Z2047⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7246 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4654,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1447,(R (R Z5475 u27 27) u114 114),Z1447,Z1447⟩,⟨Z2256,Z6675,Z2256,Z2256⟩,⟨Z3470,(R Z7422 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4993 u78 78) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z6831,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3691,Z7606,Z3691,Z3691⟩⟩,⟨⟨Z1015,(R (R Z5132 u100 100) u114 114),Z1015,Z1015⟩,⟨Z1900,(R (R Z5669 u100 100) u106 106),Z1900,Z1900⟩,⟨(R u126 Z2818 126),(R Z6958 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3879,Z7777,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4436,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z5307,Z1210,Z1210⟩,⟨(R Z2079 u100 100),Z5800,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7279,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4909 u78 78) u100 100),Z606,Z606⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5499 u27 27),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2328,Z6756,Z2328,Z2328⟩,⟨Z3519,(R Z7466 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5023 u78 78) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R Z5592 u100 100) u114 114),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6862 u119 119),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3739,Z7634,Z3739,Z3739⟩⟩,⟨⟨Z1053,Z5161,Z1053,Z1053⟩,⟨Z1931,(R Z5688 u100 100),Z1931,Z1931⟩,⟨Z2916,Z7003,Z2916,Z2916⟩,⟨(R Z4130 u27 27),(R Z7815 u52 52),(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4206 u100 100),(R Z7839 u119 119),(R u1 Z38 1)⟩,⟨(R Z1098 u54 54),(R Z5213 u27 27),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7175,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4506 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1234,(R Z5439 u27 27),Z1234,Z1234⟩,⟨Z2207,(R Z5853 u114 114),Z2207,Z2207⟩,⟨Z3373,Z7328,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4956 u27 27) u78 78) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),(R (R Z5526 u100 100) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2429,Z6787,Z2429,Z2429⟩,⟨Z3596,Z7494,Z3596,Z3596⟩⟩,⟨⟨Z952,(R Z5091 u27 27),Z952,Z952⟩,⟨(R Z1815 u100 100),Z5623,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2665 u119 119),Z6910,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3818,(R Z7683 u52 52),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4332 u27 27) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1128 u94 94),Z5240,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5757 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7222,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4595,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1388 u92 92),(R Z5459 u27 27),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,Z6279,Z2239,Z2239⟩,⟨Z3430,(R Z7387 u119 119),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4979 u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5548 u106 106),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2472,Z6812,Z2472,Z2472⟩,⟨Z3651,Z7552,Z3651,Z3651⟩⟩,⟨⟨Z982,(R Z5117 u106 106),Z982,Z982⟩,⟨Z1871,(R Z5656 u100 100),Z1871,Z1871⟩,⟨Z2752,Z6940,Z2752,Z2752⟩,⟨Z3860,Z7720,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z267,(R Z4362 u27 27),Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5270 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,(R (R Z5777 u106 106) u114 114),Z2053,Z2053⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7264 u119 119),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R Z4674 u114 114),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨Z1461,(R Z5479 u27 27),Z1461,Z1461⟩,⟨(R u76 Z2278 76),Z6716,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3475,Z7438,Z3475,Z3475⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4997 u78 78) u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5574 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),Z6835,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨(R Z1021 u92 92),Z5141,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1908,(R (R Z5674 u100 100) u114 114),Z1908,Z1908⟩,⟨Z2829,Z6966,Z2829,Z2829⟩,⟨(R Z4052 u78 78),(R Z7793 u119 119),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4464,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R (R Z5419 u27 27) u100 100),Z1217,Z1217⟩,⟨(R u57 Z2086 57),(R Z5805 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z7284,Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4919 u78 78),Z618,Z618⟩,⟨(R u62 Z1515 62),(R Z5506 u27 27),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨Z3528,Z7470,Z3528,Z3528⟩⟩,⟨⟨Z880,(R Z5040 u78 78),Z880,Z880⟩,⟨(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),(R Z5596 u100 100),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114)⟩,⟨Z2630,(R Z6868 u119 119),Z2630,Z2630⟩,⟨Z3759,(R Z7641 u52 52),Z3759,Z3759⟩⟩,⟨⟨Z1064,Z5170,Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5693 u100 100) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z7014 u52 52),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,⟨Z4148,(R Z7821 u52 52),Z4148,Z4148⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30653 ok30653)
