import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 9150503893848021368884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118761216065672) (lf 1130534359092019232) (lf 118761216065672) (lf 118761216065672)) (lf 108203214782563847118798918)) (node (node (lf 24740957921293) (lf 15301640199) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438747488291) (lf 9150593979034708475980) (lf 32438747488291) (lf 32438747488291)) (node (lf 62128917192781) (lf 1130534361910591562) (lf 62128917192781) (lf 62128917192781)) (lf 974965)) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 126458467762266) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415255) (lf 8191327223218675843084) (lf 135804250415255) (lf 135804250415255)) (lf 2007277)) (node (node (lf 84628054144109948558278664) (lf 126454307012636) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4765294659) (lf 1130493675819008012) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 8781623050071129653290) (lf 123710025195727) (lf 123710025195727)) (lf 3309863))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 8486511179185817124916) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300482) (lf 1130517866820010022) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129454243941)) (node (node (lf 918828891648401540) (lf 8412490000317058220056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131661) (lf 8412679184486756958292) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 7231754255613330292744) (lf 16174948497) (lf 16174948497)) (lf 2023635)) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577257623) (lf 9150621013826612281444) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769429) (lf 882786897804951572) (lf 66526963769429) (lf 66526963769429)) (lf 3285391)) (node (node (lf 50031738740763) (lf 7527109346167288709164) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1071978764487688286) (lf 123710025212065) (lf 123710025212065)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 9150539925943575281722) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 138001863180336) (lf 112713566560397) (lf 112713566560397)) (lf 15906676941)) (node (node (lf 1187975) (lf 8043618169236979400728) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8855473099850629562452) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8191291192222633558024) (lf 14698569875) (lf 14698569875)) (lf 2007221)) (node (node (lf 7822230218758660702340) (lf 7822230220953321111580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 32439015923739) (lf 136355548954736) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 8781415873493153955862) (lf 15101272217) (lf 15101272217)) (lf 3260685)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 1130493676490096662) (lf 15369543813) (lf 15369543813)) (lf 7181492323) (lf 3547567))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1035930175990972474) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 1130514570298343492) (lf 7449731147) (lf 7449731147)) (lf 1080995317645164718)) (node (node (lf 5436088337) (lf 8486457120597125791768) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 7969660049559096819724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140754200477940)) (node (node (lf 13745439023113) (lf 9150503880653881835548) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1130514566271811592) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1071941381092343834) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 990879889489035404) (lf 1116987273641803820) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 1130507970409906202) (lf 127008023044291) (lf 127008023044291)) (lf 1099008066820260036) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 123705863938201) (lf 8265096207105371308084) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979623499) (lf 1130507971080994852) (lf 58829979623499) (lf 58829979623499)) (lf 131407143526567)) (node (node (lf 81000833945388945089052676) (lf 6641530511643681980440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 9150611993433217990732) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 1130534362313244752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974899)) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 9150666044325327929434) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1071933684510949388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097)) (node (node (lf 88520954929289) (lf 131951865233436) (lf 88520954929289) (lf 88520954929289)) (node (lf 5570617411) (lf 1130507969470382092) (lf 5570617411) (lf 5570617411)) (node (lf 123160269373654) (lf 1071975465952673840) (lf 123160269373654) (lf 123160269373654)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 9150611980239078457396) (lf 15235063971) (lf 15235063971)) (node (lf 119860593516738) (lf 1130534359494672422) (lf 119860593516738) (lf 119860593516738)) (lf 1621357445551800420)) (node (node (lf 139271) (lf 94568200896536) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 9150548947436481200212) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8781316786604770230280) (lf 6107603027) (lf 6107603027)) (lf 2056371)) (node (node (lf 99516339658901) (lf 7527046286976412385308) (lf 99516339658901) (lf 99516339658901)) (node (lf 135251876954262) (lf 9150666049822886068324) (lf 135251876954262) (lf 135251876954262)) (node (lf 123709622509781) (lf 972858890352525332) (lf 123709622509781) (lf 123709622509781)) (lf 3482023)) (node (node (lf 85232590957989897477251082) (lf 8486340038001930223660) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940561512599404548) (lf 1130512368053829652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123709890961569) (lf 3227961))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 9150548933142830039098) (lf 12148121765) (lf 12148121765)) (node (lf 8117504253868195217548) (lf 138003205521456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 1695879) (lf 8855274908481676066840) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 14227947604) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623812) (lf 5534689831825006821388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798679)) (node (node (lf 47830836387863) (lf 8486313007608072929308) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178115550791936065562) (lf 138001997799494) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 7674755344256643710998) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 10478020865789331144716) (lf 9150548925446248644652) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 1130507970141470742) (lf 1630279) (lf 1630279)) (lf 15504007363) (lf 3211591))) (node (node (node (lf 1188963496369373188) (lf 10200743947) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503581351) (lf 1080966172667363386) (lf 15503581351) (lf 15503581351)) (node (lf 14027448523) (lf 138001863475268) (lf 14027448523) (lf 14027448523)) (lf 62129856913457)) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1117010363385987158) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 6051207673089068548108) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 48930482233367) (lf 8486457122796149047324) (lf 48930482233367) (lf 48930482233367)) (node (lf 174826577051678) (lf 137997836943368) (lf 174826577051678) (lf 174826577051678)) (node (lf 14832853197) (lf 90166933192740) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 6375612447) (lf 136350985551916) (lf 6375612447) (lf 6375612447)) (node (lf 13356277897) (lf 1130517866014703642) (lf 13356277897) (lf 13356277897)) (lf 1099008066820014244) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 116560312827956) (lf 10805780625) (lf 10805780625)) (node (lf 99740291179273090748661770) (lf 90168208719908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407143297191)) (node (node (lf 112710479126669) (lf 9150287705672744402968) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 9150621000632472748108) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16174948559) (lf 1130534362850115672) (lf 16174948559) (lf 16174948559)) (lf 811059)) (node (node (lf 46731190509587) (lf 1035911484293300248) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 9150612004428334268512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 7969741118750436147220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105585)) (node (node (lf 720660063086346376) (lf 7822230229749414133804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 972854493581082636) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 972881980096708670) (lf 1843297) (lf 1843297)) (lf 3522861))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 12080463924) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1130512369530224682) (lf 42336231399437) (lf 42336231399437)) (lf 61030076604459)) (node (node (lf 253963) (lf 8264952076524132401176) (lf 253963) (lf 253963)) (node (lf 95119165653132) (lf 8412724220483030745172) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430150867) (lf 720650714149552136) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450)) (node (node (lf 117110136316053) (lf 8412490002516081475612) (lf 117110136316053) (lf 117110136316053)) (node (lf 20938391576) (lf 1117019159479009382) (lf 20938391576) (lf 20938391576)) (node (lf 136904298930391) (lf 7010456384819777716246) (lf 136904298930391) (lf 136904298930391)) (lf 3211529)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 972858891627593748) (lf 117111747289283) (lf 117111747289283)) (lf 8302034753247350751392) (lf 3359035))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 9150566947541339553850) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898083468) (lf 1130512370872401982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 8486421091800106762264) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 981902373625217110) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 6124985642184786214924) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 10256777031044749778950) (lf 98966515908636) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1126004372998078618) (lf 1130484879457419272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696388194831515674) (lf 999881587628425238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162391)) (node (node (lf 86322065875085) (lf 8412724198492798189612) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 1130522263792844822) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 55531981545509) (lf 3342663))) (node (node (node (lf 10268844169) (lf 12080021511) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 136351925076026) (lf 11208532105) (lf 11208532105)) (node (lf 13893198023) (lf 1130522267014070342) (lf 13893198023) (lf 13893198023)) (lf 1657386792662138928)) (node (node (lf 936836693155217544) (lf 8855401009271242670104) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 7453160222693544607756) (lf 52232641470487) (lf 52232641470487)) (lf 1007677)) (node (node (lf 18143619751945) (lf 8265105201110486532124) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 666609718919331852) (lf 1564847) (lf 1564847)) (node (lf 14832804045) (lf 8191264187117543702566) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 4228112407) (lf 8264979113515059462196) (lf 4228112407) (lf 4228112407)) (node (lf 14564335813) (lf 1130534358689366042) (lf 14564335813) (lf 14564335813)) (lf 57731273252903) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 117659824472116) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 120410416455883) (lf 1130507971215212582) (lf 120410416455883) (lf 120410416455883)) (lf 1071983720075411622)) (node (node (lf 112711552835717) (lf 7527046284777389129752) (lf 112711552835717) (lf 112711552835717)) (node (lf 102266259726498) (lf 9150666036628746534988) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027432081) (lf 5460866824533992112136) (lf 14027432081) (lf 14027432081)) (lf 2056437)) (node (node (lf 46732801187861) (lf 1080947480969691160) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 15033253984) (lf 12013854871) (lf 12013854871)) (node (lf 48934106603545) (lf 972858889278455828) (lf 48934106603545) (lf 48934106603545)) (lf 3195139)) (node (node (lf 1269787) (lf 8486313016404165951532) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1130488178797658132) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 8781650085962545086532) (lf 53332287299617) (lf 53332287299617)) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404707) (lf 9150503897146556252218) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724082885) (lf 1130525563669954602) (lf 114912724082885) (lf 114912724082885)) (lf 13355992207350703931434)) (node (node (lf 385055) (lf 9150395792063801491480) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 765686706665242632) (lf 14698602707) (lf 14698602707)) (lf 958517)) (node (node (lf 117110136283269) (lf 9150359765465805717532) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885013) (lf 738672805482364950) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 119857237680274) (lf 112161729380396) (lf 119857237680274) (lf 119857237680274)) (node (lf 15369609413) (lf 81372115697684) (lf 15369609413) (lf 15369609413)) (lf 9445746396616225063072) (lf 3244351))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 1324083581831888902) (lf 123157785346106) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6376005711) (lf 1130525565012131902) (lf 6376005711) (lf 6376005711)) (lf 131957436235982)) (node (node (lf 2214731785) (lf 112160387203096) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 8855446079352376918102) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (lf 8121147481)) (node (node (lf 14429659287) (lf 837755299711893532) (lf 14429659287) (lf 14429659287)) (node (lf 4094124061) (lf 1130493675550572552) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 8191291202118238208026) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 720662262378037388) (lf 9150611975841031946284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503777987) (lf 1130493676758532122) (lf 15503777987) (lf 15503777987)) (lf 13134604253569890156580) (lf 3293515))) (node (node (node (lf 221195) (lf 1008923970718318603) (lf 221195) (lf 221195)) (node (lf 1360008) (lf 9150548943038434689100) (lf 1360008) (lf 1360008)) (node (lf 16040714439) (lf 1130517869235929162) (lf 16040714439) (lf 16040714439)) (lf 132507124990160)) (node (node (lf 1812127763) (lf 981868288764755992) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8191102043237306908684) (lf 119311441748119) (lf 119311441748119)) (lf 2056413)) (node (node (lf 2214797321) (lf 123155772080156) (lf 2214797321) (lf 2214797321)) (node (lf 17181425824) (lf 720652914045222924) (lf 17181425824) (lf 17181425824)) (node (lf 53332690034775) (lf 93465468076074) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 53328528793629) (lf 9150422829054728552500) (lf 53328528793629) (lf 53328528793629)) (node (lf 118761216065732) (lf 1130507970812559392) (lf 118761216065732) (lf 118761216065732)) (lf 65428391780423) (lf 3473755))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 112162266251316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118761216049288) (lf 1130494776941264932) (lf 118761216049288) (lf 118761216049288)) (lf 108203214782563847118798886)) (node (node (lf 24740957888517) (lf 15435874315) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827831894059) (lf 123158993305676) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 1130522267685158992) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007735)) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 1080983764853407834) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 972854492306014220) (lf 122609976631495) (lf 122609976631495)) (lf 2007261)) (node (node (lf 88520954929301) (lf 1116978477548781596) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 1130494775330652172) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 1071950177185366058) (lf 123710025162959) (lf 123710025162959)) (lf 3326247))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8855446060660679245876) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1130522264866586662) (lf 113263389532354) (lf 113263389532354)) (lf 66527500755045)) (node (node (lf 918828892453732493) (lf 8486276976612030644248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538124898341) (lf 8486466160781729382484) (lf 33538124898341) (lf 33538124898341)) (node (lf 8855446076609906966672) (lf 7453115184498247565320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023603)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465551376534) (lf 126459138850916) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287332377) (lf 7674755343157132083220) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 50031738707987) (lf 7896044227642150830124) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021443) (lf 1130496974890811412) (lf 55531042021443) (lf 55531042021443)) (lf 123710025179345) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 116560715481146) (lf 12148056227) (lf 12148056227)) (node (lf 114912724033677) (lf 138001997414448) (lf 114912724033677) (lf 114912724033677)) (lf 15906676909)) (node (node (lf 1433745) (lf 8264979098121896673304) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 9150621005030519259220) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 972852293282758664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023543)) (node (node (lf 7822230220957683957892) (lf 7896017197248293535772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665770) (lf 137999045009434) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 8191210135125922136086) (lf 16711884953) (lf 16711884953)) (lf 3293453)) (node (node (lf 18143888236557) (lf 8265105209906579554348) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 1130494776001740822) (lf 117111747289221) (lf 117111747289221)) (lf 15504023779) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857349639) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368227) (lf 8855473085556978401338) (lf 1368227) (lf 1368227)) (node (lf 6375989319) (lf 1130517868833275972) (lf 6375989319) (lf 6375989319)) (lf 131407076245678)) (node (node (lf 5436219409) (lf 954846691000483864) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1035945569153761366) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754200461528)) (node (node (lf 1677910037) (lf 7896161312436369653788) (lf 1677910037) (lf 1677910037)) (node (lf 1432179320012783646) (lf 1130517864806744072) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9224371956382669815962) (lf 972865487422292000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083)) (node (node (lf 2214846491) (lf 11543593004) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 1130511268944838682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1099008066820260004) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 8412670159695316156468) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1130514568150859812) (lf 58829979639883) (lf 58829979639883)) (lf 127008828350631)) (node (node (lf 81000834017446539126980612) (lf 6862891440528599253016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 125358016593996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 1130525566756962392) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1007715)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 131956025983066) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 675621314945531924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081)) (node (node (lf 119307817394327) (lf 136349911810076) (lf 119307817394327) (lf 119307817394327)) (node (lf 6644359235) (lf 1130512367516958732) (lf 6644359235) (lf 6644359235)) (node (lf 123160269373646) (lf 122052770775088) (lf 123160269373646) (lf 123160269373646)) (lf 3260715))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 138000118186026) (lf 1679437) (lf 1679437)) (lf 1621361844068098150)) (node (node (lf 253969) (lf 6862999526919656341528) (lf 253969) (lf 253969)) (node (lf 11068316684945203691532) (lf 117661971955796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5704933395) (lf 6272568599774962565128) (lf 5704933395) (lf 5704933395)) (lf 1859795)) (node (node (lf 117108525703317) (lf 7822194192156302082076) (lf 117108525703317) (lf 117108525703317)) (node (lf 135252682260630) (lf 131956697071716) (lf 135252682260630) (lf 135252682260630)) (node (lf 14564384981) (lf 8781623037976501747732) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 85232590957988797898440714) (lf 837764095804915756) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13758931139) (lf 1130514567077117972) (lf 13758931139) (lf 13758931139)) (lf 123709890896033) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 117660227125306) (lf 11611185285) (lf 11611185285)) (node (lf 8707800064226900869260) (lf 138003608223792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856929895)) (node (node (lf 1695919) (lf 9150422813661565763608) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 9150666041026793046100) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 5682263784414951669772) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712130791)) (node (node (lf 10256524826167014998022) (lf 810733701947621404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 138002266234954) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 8191291199919214952470) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 10478020867438799912972) (lf 117659287601196) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12027664488512300269574) (lf 1130512368188047382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15504007331) (lf 3227975))) (node (node (node (lf 1188963496839159814) (lf 1116987273641295879) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1892519) (lf 12483117114) (lf 1892519) (lf 1892519)) (node (lf 14027448519) (lf 1130534361507938372) (lf 14027448519) (lf 14027448519)) (lf 62129856716849)) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 14362165334) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 6272568601973985820684) (lf 52232775720983) (lf 52232775720983)) (lf 1007675)) (node (node (lf 1677910025) (lf 8855392004271011168284) (lf 1677910025) (lf 1677910025)) (node (lf 1432179320012783646) (lf 1130534357481406472) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832853149) (lf 972867686445547556) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 2080595991) (lf 7527109350565335220276) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 1130522264061280282) (lf 14564335815) (lf 14564335815)) (lf 1892455) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 8265105214304626065460) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385855918090) (lf 1130534359360454692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805189808295)) (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (node (lf 95669055742114) (lf 126457528238156) (lf 95669055742114) (lf 95669055742114)) (node (lf 132506252353743) (lf 138003608305758) (lf 132506252353743) (lf 132506252353743)) (lf 679987)) (node (node (lf 29139004497941) (lf 8855473066865280729112) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566636692) (lf 125359358771296) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777753) (lf 747678908983590932) (lf 1777753) (lf 1777753)) (lf 2105569)) (node (node (lf 972861642219094152) (lf 7896017206044386557996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 999903577860980798) (lf 53332690018385) (lf 53332690018385)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 9150666023434607001652) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1130514568553513002) (lf 44535388872717) (lf 44535388872717)) (lf 13355992209000575549514)) (node (node (lf 385035) (lf 8412526029114077249560) (lf 385035) (lf 385035)) (node (lf 129753983303844) (lf 8486511196778003169364) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (lf 991349)) (node (node (lf 99516339626117) (lf 8486276978811053899804) (lf 99516339626117) (lf 99516339626117)) (node (lf 20938948660) (lf 15435907174) (lf 20938948660) (lf 20938948660)) (node (lf 16711885015) (lf 8191048005539336503318) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 120409073885339) (lf 7822338316140471222316) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840311491) (lf 1130522263658627092) (lf 125907840311491) (lf 125907840311491)) (lf 9445746397716005191840) (lf 3473723))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 119859250413626) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1130514569895690302) (lf 1695823) (lf 1695823)) (lf 13503516619794991923246)) (node (node (lf 2214731789) (lf 918817893981454360) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 6272559594774731063308) (lf 119311307530389) (lf 119311307530389)) (lf 2023655)) (node (node (lf 10256777031044682629126) (lf 8264979100320919928860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126002723126591642) (lf 1130485978969063432) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350219) (lf 8191102050933888303130) (lf 122610379350219) (lf 122610379350219)) (lf 3211543)) (node (node (lf 88521223348365) (lf 9150593961442522431532) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 1130525562327777302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 1187977) (lf 12080021515) (lf 1187977) (lf 1187977)) (node (lf 11141415048) (lf 8265096220299510841420) (lf 11141415048) (lf 11141415048)) (node (lf 14966972619) (lf 1130525565549002822) (lf 14966972619) (lf 14966972619)) (lf 1657386792259289136)) (node (node (lf 1204243) (lf 9150548914451132366872) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 8486511200076538052698) (lf 1532083) (lf 1532083)) (node (lf 65427317907527) (lf 7674521151578461880332) (lf 65427317907527) (lf 65427317907527)) (lf 208915397509180)) (node (node (lf 1677893641) (lf 117658213859356) (lf 1677893641) (lf 1677893641)) (node (lf 17248542881) (lf 1130484879725854732) (lf 17248542881) (lf 17248542881)) (node (lf 14832803997) (lf 972868785957175334) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 6375596055) (lf 8486340042399976734772) (lf 6375596055) (lf 6375596055)) (node (lf 14027366537) (lf 1130494776672829472) (lf 14027366537) (lf 14027366537)) (lf 61029808365639) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9150566944242804670516) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1130511269750145062) (lf 120410282221763) (lf 120410282221763)) (lf 1108012517094375590)) (node (node (lf 112711552966797) (lf 7822194189957278826520) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 131955086458956) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 6051162634893771505672) (lf 132505178579089) (lf 132505178579089)) (lf 2007267)) (node (node (lf 86321931657363) (lf 1116976278525526040) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819161239) (lf 9150666047623862812768) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769431) (lf 81370840170516) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 32437673631771) (lf 8855247897879028072492) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 999917871512141912) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 112162668904506) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 138000118644778) (lf 114912724082829) (lf 114912724082829)) (lf 16175177957)) (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 9150611997831264501844) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 7453367386077380771848) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33539064422427) (lf 1117024657037197418) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 8191102048734865047574) (lf 14564368537) (lf 14564368537)) (lf 3178765)) (node (node (lf 119859250954395) (lf 7896161321232462676012) (lf 119859250954395) (lf 119859250954395)) (node (lf 13758931077) (lf 1130534358286712852) (lf 13758931077) (lf 13758931077)) (lf 1859683) (lf 3277119))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1026922976736215098) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 138001460822078) (lf 7449747535) (lf 7449747535)) (lf 131957436235950)) (node (node (lf 3288473609) (lf 7896161310237346398232) (lf 3288473609) (lf 3288473609)) (node (lf 1071961176664260774) (lf 9150593984532266614870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 7305577262904345001996) (lf 121510330671253) (lf 121510330671253)) (lf 8121032793)) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 1130496974085505032) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 8191327230915257237530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326231)) (node (node (lf 990879889489084564) (lf 125355869110316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430101703) (lf 1130494776270176282) (lf 14430101703) (lf 14430101703)) (lf 13134604255219358924836) (lf 3342667))) (node (node (node (lf 352267) (lf 14362001419) (lf 352267) (lf 352267)) (node (lf 1343624) (lf 117661435084876) (lf 1343624) (lf 1343624)) (node (lf 16040845519) (lf 1130522267282505802) (lf 16040845519) (lf 16040845519)) (lf 1153054011731837136)) (node (node (lf 10134659219) (lf 8855419023669752184856) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1035947768177016922) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 765688909446594572) (lf 122610110881991) (lf 122610110881991)) (lf 2105589)) (node (node (lf 48930482233353) (lf 9150611967044938924060) (lf 48930482233353) (lf 48930482233353)) (node (lf 17181425824) (lf 720652914447876108) (lf 17181425824) (lf 17181425824)) (node (lf 12913153249393756454942) (lf 8191237167718802685994) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211559)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (node (lf 972891882010476680) (lf 1130512368859136032) (lf 972891882010476680) (lf 972891882010476680)) (lf 65428391780391) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 7896161325630509187124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 1130496975964553252) (lf 1663051) (lf 1663051)) (lf 108203214755541699262988326)) (node (node (lf 42334217805837) (lf 131948912394247) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8486529206778466173004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1130525566220091472) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974947)) (node (node (lf 12013723795) (lf 1008889886529028120) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 1117012562409242714) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 999876090070286348) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 84122774184073) (lf 10469851164) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570601027) (lf 1130496974353940492) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099727) (lf 999917870841004080) (lf 122610245099727) (lf 122610245099727)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 9150593965840568942644) (lf 11476967587) (lf 11476967587)) (node (lf 119860593524939) (lf 1130525563401519142) (lf 119860593524939) (lf 119860593524939)) (lf 66528037642343)) (node (node (lf 918828892453707908) (lf 774702705905336344) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741897609229) (lf 963886875604074580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7674476113383164837896) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 135252682358950) (lf 1117018059967381604) (lf 135252682358950) (lf 135252682358950)) (node (lf 66526426865689) (lf 909808495569223700) (lf 66526426865689) (lf 66526426865689)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 8264979109117012951084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 137998641790996) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179297) (lf 3178809))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 8043744288718243676218) (lf 15369281699) (lf 15369281699)) (node (lf 130305886822541) (lf 138002265882672) (lf 130305886822541) (lf 130305886822541)) (lf 15906480301)) (node (node (lf 1695889) (lf 8486340027006813945880) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 999873891047030792) (lf 46734814781461) (lf 46734814781461)) (lf 8121147495)) (node (node (lf 7822230220957885309060) (lf 8264952078723155656732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558541550665754) (lf 137999850315814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843240088) (lf 7453367393773962166294) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3162383)) (node (node (lf 15944730714125) (lf 8486466138791496826924) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1130496975025029142) (lf 125908377182341) (lf 125908377182341)) (lf 15369789635) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857349643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 9150620990736868098106) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1130522266879852612) (lf 7449731143) (lf 7449731143)) (lf 1974385)) (node (node (lf 9731940489) (lf 8855392002071987912728) (lf 9731940489) (lf 9731940489)) (node (lf 1369155862660497424) (lf 9150621006130030886998) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834291348) (lf 666609717644263436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056315)) (node (node (lf 18143619768329) (lf 8265096193911231774748) (lf 18143619768329) (lf 18143619768329)) (node (lf 174826577149982) (lf 1130522262853320712) (lf 174826577149982) (lf 174826577149982)) (node (lf 15101305051) (lf 999887085186564128) (lf 15101305051) (lf 15101305051)) (lf 3293467)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 14027382981) (lf 1130512368456482842) (lf 14027382981) (lf 14027382981)) (lf 1099004218327990436) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 8855392017465150701620) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979607107) (lf 1130522264732368932) (lf 58829979607107) (lf 58829979607107)) (lf 135805726941383)) (node (node (lf 81000834017453136398098442) (lf 8412417942723020161048) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082665643) (lf 1035940071595622476) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448525) (lf 134704670769240) (lf 14027448525) (lf 14027448525)) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 9150611964845915668504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751396) (lf 136354072559706) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076770979996205891734) (lf 7969714097152671875092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105593)) (node (node (lf 119307280507017) (lf 6862999537914772619308) (lf 119307280507017) (lf 119307280507017)) (node (lf 13356277955) (lf 1130514566540247052) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 1071978764487606320) (lf 123160269340878) (lf 123160269340878)) (lf 3309867))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 9150620987438333214772) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1130507971483648042) (lf 44535388921925) (lf 44535388921925)) (lf 1621361844068098148)) (node (node (lf 385041) (lf 7822230218754297856024) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 981901274113589332) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 675614717875765256) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 99516071190661) (lf 8043555121041219354652) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989973884518550) (lf 136354743648356) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441764505) (lf 8781650059574266019860) (lf 119311441764505) (lf 119311441764505)) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 8855274919476792344620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 1130517865612050452) (lf 14295802051) (lf 14295802051)) (lf 141302345375905) (lf 3309881))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 981886980462428218) (lf 15369347237) (lf 15369347237)) (node (lf 8707854109071898132620) (lf 16845176880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110620845065368920025317422)) (node (node (lf 113261375783046) (lf 102264782405656) (lf 113261375783046) (lf 113261375783046)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 5903624713299868942348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712130775)) (node (node (lf 84023517438318590189256710) (lf 8855247889082935050268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 138003608412254) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 8191327228716233981974) (lf 50033349713947) (lf 50033349713947)) (lf 3293455)) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106338197510) (lf 1130514567211335702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1035953273856082082) (lf 3260743))) (node (node (node (lf 10268778629) (lf 11543085063) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 9150666026733141884986) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 1130514570432561222) (lf 14966989007) (lf 14966989007)) (lf 62129454063665)) (node (node (lf 14026940553) (lf 8486466127796380549144) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 9150666042126304673878) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 675616913140924428) (lf 48934106488855) (lf 48934106488855)) (lf 2056411)) (node (node (lf 48929945346057) (lf 9150539909450900865052) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564859) (lf 666609718516678668) (lf 1564859) (lf 1564859)) (node (lf 15101305045) (lf 1071946878650482724) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 4228112411) (lf 7822257255745224917044) (lf 4228112411) (lf 4228112411)) (node (lf 14027382921) (lf 1130525562596212762) (lf 14027382921) (lf 14027382921)) (lf 61029942616135) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 8855401024664405458996) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 1130496976098770982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1108016365720846534)) (node (node (lf 95118293049477) (lf 6641602569237720039448) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259734699) (lf 1117004865827848268) (lf 102266259734699) (lf 102266259734699)) (node (lf 15101206733) (lf 1130534363252768862) (lf 15101206733) (lf 15101206733)) (lf 111830139851395718072385586)) (node (node (lf 46731190542357) (lf 9150620972045170425880) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259559) (lf 9150621011627589025888) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348821) (lf 7969759133148945661972) (lf 53332287348821) (lf 53332287348821)) (lf 3162371)) (node (node (lf 972865490711134344) (lf 8264952087519248678956) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13624729795) (lf 1130534357749841932) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1071961172301643838) (lf 53332690018337) (lf 53332690018337)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 131953475846196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104460) (lf 1130517867088445482) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13355992209000575549482)) (node (node (lf 647179) (lf 8486313005409049673752) (lf 647179) (lf 647179)) (node (lf 129753983303820) (lf 8855446078252865290324) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916739) (lf 738665108900970504) (lf 14295916739) (lf 14295916739)) (lf 958565)) (node (node (lf 117108525670533) (lf 774704904928591900) (lf 117108525670533) (lf 117108525670533)) (node (lf 20938948632) (lf 9150666050922397696102) (lf 20938948632) (lf 20938948632)) (node (lf 14564384921) (lf 720658410730946582) (lf 14564384921) (lf 14564384921)) (lf 3260681)) (node (node (lf 120409073868947) (lf 8043699245025388494892) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377182403) (lf 1130525562193559572) (lf 125908377182403) (lf 125908377182403)) (lf 9445746397716005126304) (lf 3506491))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 8412724206189379584058) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 1130517868430622782) (lf 5436465227) (lf 5436465227)) (lf 132507192058063)) (node (node (lf 3288473613) (lf 8855355973274968883224) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8412724221582542372950) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 666609713886167052) (lf 117112149942421) (lf 117112149942421)) (lf 2023639)) (node (node (lf 10268893331) (lf 8412553052910864777244) (lf 10268893331) (lf 10268893331)) (node (lf 4094124085) (lf 1130488177992351752) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 8191120065332397817882) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 121506840682645) (lf 123156845821996) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165251) (lf 1130534358420930582) (lf 13893165251) (lf 13893165251)) (lf 13134604255219359170628) (lf 3195211))) (node (node (node (lf 1253513) (lf 981886982408585274) (lf 1253513) (lf 1253513)) (node (lf 1360036) (lf 9150539935839179931724) (lf 1360036) (lf 1360036)) (node (lf 16040714443) (lf 138001997692998) (lf 16040714443) (lf 16040714443)) (lf 132507192107217)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 123159932829786) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 7453178237092054122508) (lf 52232641372183) (lf 52232641372183)) (lf 2105595)) (node (node (lf 48929945329673) (lf 8486484144393913319452) (lf 48929945329673) (lf 48929945329673)) (node (lf 1556640) (lf 1130485979237498892) (lf 1556640) (lf 1556640)) (node (lf 14832738461) (lf 8781623047872106397734) (lf 14832738461) (lf 14832738461)) (lf 3293473)) (node (node (lf 6375858207) (lf 837768493851426868) (lf 6375858207) (lf 6375858207)) (node (lf 14564237449) (lf 1130496975696117792) (lf 14564237449) (lf 14564237449)) (lf 61029808365607) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 1130512369261789222) (lf 120410416439491) (lf 120410416439491)) (lf 1108016365720617126)) (node (node (lf 774704907479523460) (lf 7895981166252251250712) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 6272523563778688778248) (lf 16175079633) (lf 16175079633)) (lf 2056439)) (node (node (lf 99516071190675) (lf 10201415704) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577454247) (lf 136354475212896) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348761) (lf 1071938082557001748) (lf 53332287348761) (lf 53332287348761)) (lf 3227907)) (node (node (lf 50031738724379) (lf 9150395803058917769260) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 738671711003901972) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 8781650096957661364312) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 7896161328929044070458) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 1130534359763107882) (lf 121509793849541) (lf 121509793849541)) (lf 16175177933)) (node (node (lf 647215) (lf 7822257240352062128152) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 7674728314962298044424) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 7822122132367603810436) (lf 6862999529118679597084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576115739) (lf 16107044970) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026649) (lf 765694403246637078) (lf 136903762026649) (lf 136903762026649)) (lf 3195149)) (node (node (lf 981886983818403986) (lf 8265096202707324796972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369674949) (lf 1130488178931875862) (lf 15369674949) (lf 15369674949)) (lf 6913040483) (lf 3309887))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 1324114368157466630) (lf 9150611983537613340730) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214727) (lf 1130534361105285182) (lf 5302214727) (lf 5302214727)) (lf 1080995317645164718)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 123159664394326) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406084) (lf 7453151215494289850380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312)) (node (node (lf 963853893275631750) (lf 9150422815860589019164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074909) (lf 137997836484616) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675162) (lf 972862188887408666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408153)) (node (node (lf 990879889489084556) (lf 9150620983040286703660) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503843527) (lf 1130496975293464602) (lf 15503843527) (lf 15503843527)) (lf 130307497681061) (lf 3391821))) (node (node (node (lf 614411) (lf 119853881704455) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 9150566957436944203852) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1130525565817438282) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140753663541456)) (node (node (lf 10403094675) (lf 9150566928849641881624) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8855473103149164445786) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 936825693676109836) (lf 122610110881943) (lf 122610110881943)) (lf 2105581)) (node (node (lf 5972959257) (lf 125354795368476) (lf 5972959257) (lf 5972959257)) (node (lf 2097312) (lf 1130491476795719692) (lf 2097312) (lf 2097312)) (node (lf 12913148743045081579550) (lf 8191327239711350259754) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227943)) (node (node (lf 53328528777233) (lf 8265060178308352278580) (lf 53328528777233) (lf 53328528777233)) (node (lf 114362498449544) (lf 1130514567882424352) (lf 114362498449544) (lf 114362498449544)) (lf 61029808136231) (lf 3277151))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 10805813401) (lf 8043735278220454035508) (lf 10805813401) (lf 10805813401)) (node (lf 58829040083011) (lf 137999715532836) (lf 58829040083011) (lf 58829040083011)) (lf 131407143526599)) (node (node (lf 80999653353768227677749252) (lf 6346382606463792283672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8855464088253328293964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 138002668781648) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974931)) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 14630600794) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 8781650055176219508748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058959936815324)) (node (node (lf 119307280507029) (lf 9150666010240467468316) (lf 119307280507029) (lf 119307280507029)) (node (lf 5033746499) (lf 137998104920076) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 118754235842608) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 137999850209318) (lf 119860459299010) (lf 119860459299010)) (lf 66528037642341)) (node (node (lf 139275) (lf 9150359763266782461976) (lf 139275) (lf 139275)) (node (lf 33538393350181) (lf 8855401042256591503444) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 666607518621007880) (lf 5839167571) (lf 5839167571)) (lf 2056403)) (node (node (lf 86321931657349) (lf 6862963500321660567580) (lf 86321931657349) (lf 86321931657349)) (node (lf 135252682358934) (lf 15301689444) (lf 135252682358934) (lf 135252682358934)) (node (lf 66526963769369) (lf 936830093333495828) (lf 66526963769369) (lf 66526963769369)) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 8412553061706957799468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953868503918561476612) (lf 1130507970007253012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025113761) (lf 3211577))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 8265105217603160948794) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132676) (lf 138002668585008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080994217999302828)) (node (node (lf 1433735) (lf 837753100688637976) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1117009263874359380) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 8781650052977196253192) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 1237015) (lf 8412526031313100505116) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 138000118751274) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 7674728322658879438870) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 10478020867438799962132) (lf 963864885371519020) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8412670172895966150788) (lf 137998776008726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789603) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 10200743943) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433767) (lf 126456320278586) (lf 1433767) (lf 1433767)) (node (lf 7449862223) (lf 1130525565414785092) (lf 7449862223) (lf 7449862223)) (lf 62129856913489)) (node (node (lf 10805715085) (lf 9150539907251877609496) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660481040) (lf 126458199326806) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (lf 1007723)) (node (node (lf 2214797335) (lf 8412670146501176623132) (lf 2214797335) (lf 2214797335)) (node (lf 1432179320012783646) (lf 1130525561388253192) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832853205) (lf 765702103586127908) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 4228128799) (lf 131952938975276) (lf 4228128799) (lf 4228128799)) (node (lf 14564253893) (lf 1130514567479771162) (lf 14564253893) (lf 14564253893)) (lf 9003074083391570215076) (lf 3293521)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 15100813469) (lf 9150539922645040398388) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 1130525563267301412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805726941351)) (node (node (lf 95118293082253) (lf 8855139800492854706200) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 8855473095452583051340) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206735) (lf 138003205652568) (lf 15101206735) (lf 15101206735)) (lf 811091)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 1026943867457142880) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061472918) (lf 8781388850795878055956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952545)) (node (node (lf 119307817394325) (lf 7527082324569524437036) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624713411) (lf 1130517865075179532) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 130849266532400) (lf 122610177982670) (lf 122610177982670)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1130511270018580522) (lf 44535388921869) (lf 44535388921869)) (lf 61030076801099)) (node (node (lf 647185) (lf 7896017195049270280216) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9150566961834990714964) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 6272586614173472079880) (lf 6107586579) (lf 6107586579)) (lf 1728691)) (node (node (lf 117108257235077) (lf 8264916049926136627228) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120606745) (lf 1080990361923174502) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 1071938082557460500) (lf 15101272279) (lf 15101272279)) (lf 3178761)) (node (node (lf 102814874558611) (lf 9150422824656682041388) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369543875) (lf 1103500665894404116) (lf 15369543875) (lf 15369543875)) (lf 9445746397716005191888) (lf 3326265))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 8855419042361449857082) (lf 12148056197) (lf 12148056197)) (node (lf 8707854107422429315212) (lf 138004682096688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 8412634115505134338072) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 6051198665889813790732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2040055)) (node (node (lf 10256777027746147745798) (lf 9150395794262824747036) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078634) (lf 1130480481410842632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696389844703002698) (lf 972859989864153110) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326223)) (node (node (lf 88521223397517) (lf 119858310889516) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736550504384708614) (lf 1130517865746268182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1876069) (lf 3293511))) (node (node (node (lf 1122437) (lf 11543830572) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 131953878499386) (lf 15503581351) (lf 15503581351)) (node (lf 16040730831) (lf 1130517868967493702) (lf 16040730831) (lf 16040730831)) (lf 1657386792662138960)) (node (node (lf 14027071633) (lf 963853890255241240) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 7231799293808627335180) (lf 52232641470535) (lf 52232641470535)) (lf 2056379)) (node (node (lf 5972893719) (lf 116558702215196) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 1103463281961631756) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 999890383049981990) (lf 15101305037) (lf 15101305037)) (lf 3178785)) (node (node (lf 6375596059) (lf 7896044232040197341236) (lf 6375596059) (lf 6375596059)) (node (lf 14564253833) (lf 137999044902938) (lf 14564253833) (lf 14564253833)) (lf 61029942616103) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 9150548929844295155764) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455107) (lf 137999849750566) (lf 113813212455107) (lf 113813212455107)) (lf 1108016365720846502)) (node (node (lf 112710479093893) (lf 6862963498122637312024) (lf 112710479093893) (lf 112710479093893)) (node (lf 102266125508770) (lf 13691076684) (lf 102266125508770) (lf 102266125508770)) (node (lf 16174948557) (lf 138004682096744) (lf 16174948557) (lf 16174948557)) (lf 2023669)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259543) (lf 126458870415456) (lf 12819259543) (lf 12819259543)) (node (lf 66526426882133) (lf 765693307493105684) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 972865490711117960) (lf 8412526040109193527340) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161600707) (lf 1130485979774369812) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 8191291225207982391364) (lf 53332689952801) (lf 53332689952801)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 1130522265135022122) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13355992209000575352874)) (node (node (lf 253959) (lf 8855247886883911794712) (lf 253959) (lf 253959)) (node (lf 129753983254668) (lf 9150593983432754987092) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 8191102041038283653128) (lf 14295916691) (lf 14295916691)) (lf 958549)) (node (node (lf 117110136348821) (lf 8855211860285916020764) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 6272631657866327261206) (lf 15101272277) (lf 15101272277)) (lf 3293449)) (node (node (lf 102265051635858) (lf 9150503889449974857772) (lf 102265051635858) (lf 102265051635858)) (node (lf 14295867589) (lf 134700107366420) (lf 14295867589) (lf 14295867589)) (lf 9445746397715736690848) (lf 3162431))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 9150593969139103825978) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1130522266477199422) (lf 5436465223) (lf 5436465223)) (lf 132507192058031)) (node (node (lf 5435957261) (lf 9150503878454858579992) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8486511197877514797142) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 7010429357724455305228) (lf 121510599237781) (lf 121510599237781)) (lf 2039929)) (node (node (lf 118207768879251) (lf 8486340029205837201436) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 1130491476527284232) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 8191210137324945391642) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 121506840682637) (lf 1026915280154820652) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430036163) (lf 1130491477735243802) (lf 14430036163) (lf 14430036163)) (lf 13134604255219359170596) (lf 3260747))) (node (node (node (lf 106507) (lf 1080976068271767559) (lf 106507) (lf 106507)) (node (lf 11141415048) (lf 8265105227498765598796) (lf 11141415048) (lf 11141415048)) (node (lf 14966972615) (lf 1130534361642156102) (lf 14966972615) (lf 14966972615)) (lf 140753663541484)) (node (node (lf 1812111379) (lf 8486484142194890063896) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 9150612001129799385178) (lf 1466515) (lf 1466515)) (node (lf 65427317907479) (lf 738667311682322444) (lf 65427317907479) (lf 65427317907479)) (lf 2056429)) (node (node (lf 5972893717) (lf 8412724189696705167388) (lf 5972893717) (lf 5972893717)) (node (lf 2097342) (lf 1130488178260787212) (lf 2097342) (lf 2097342)) (node (lf 1826911) (lf 8781650069469870669862) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 1318945) (lf 8855274923874838855732) (lf 1318945) (lf 1318945)) (node (lf 14564335753) (lf 137999447097376) (lf 14564335753) (lf 14564335753)) (lf 56631493189671) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300482) (lf 1130514568285077542) (lf 981897982156300482) (lf 981897982156300482)) (lf 9076870067985174806694)) (node (node (lf 918820095555379332) (lf 8264916047727113371672) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350187) (lf 8265105231896812109908) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206673) (lf 630578717843881992) (lf 15101206673) (lf 15101206673)) (lf 2023651)) (node (node (lf 117108257235091) (lf 9150666008041444212760) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577454231) (lf 8855473108646722584676) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882073) (lf 8781505944386189901844) (lf 66526426882073) (lf 66526426882073)) (lf 3252619)) (node (node (lf 50029859659795) (lf 98967589650476) (lf 50029859659795) (lf 50029859659795)) (node (lf 8338874188302428700867) (lf 1130493676355878932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 1071975465952804952) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3473779) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 8265096210403906191418) (lf 55528357404677) (lf 55528357404677)) (node (lf 130305886871749) (lf 138001460478000) (lf 130305886871749) (lf 130305886871749)) (lf 16175177901)) (node (node (lf 81605370723245044590002182) (lf 7896044216647034552344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1035944469642133588) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (lf 2007253)) (node (node (lf 7822230220957885309074) (lf 7527082315773431414812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 8191120063133374562326) (lf 16711950553) (lf 16711950553)) (lf 3244301)) (node (node (lf 119859250946194) (lf 9150539918246993887276) (lf 119859250946194) (lf 119859250946194)) (node (lf 14295801989) (lf 1130491477466808342) (lf 14295801989) (lf 14295801989)) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 1324114368627269638) (lf 125356808634426) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6375989323) (lf 1130512371275055172) (lf 6375989323) (lf 6375989323)) (lf 131957436039342)) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 9150611998930776129622) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 7674512144379207122956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058410315284696)) (node (node (lf 1253401) (lf 102265050841116) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1130512367248523272) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 999883786651680794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073)) (node (node (lf 990878240020267148) (lf 126455380754476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909063) (lf 137999044444186) (lf 15503909063) (lf 15503909063)) (lf 130307497435301) (lf 3490125))) (node (node (node (lf 1155085) (lf 14630469639) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8412724216084984234060) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 138002266128458) (lf 1712209) (lf 1712209)) (lf 140753663525072)) (node (node (lf 12013707411) (lf 119856968712216) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 9150621008329054142554) (lf 3557187621) (lf 3557187621)) (node (lf 119311441649815) (lf 76972793659404) (lf 119311441649815) (lf 119311441649815)) (lf 2105565)) (node (node (lf 5972893705) (lf 9150620974244193681436) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 738667312957390860) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 972870984980430890) (lf 123710025195735) (lf 123710025195735)) (lf 3260711)) (node (node (lf 10625473221738958618640) (lf 8855355988668131672116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118760544960648) (lf 137999447556128) (lf 118760544960648) (lf 118760544960648)) (lf 65427854647335) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p30755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc37780c303360ad447dc2b70c2b089414c419b8dea039c1be400b9c6230f40cd8e3d189e0a845ca80e71c6230f471e8c4f0576066c1508b95053a304c023807b013a02840e98bbb039e2fc430a81c10015185662786f90dee1bd437686a50d3a05dc0b98c9116d60fdc1fa8c970cee322422383ef04e219b407188f918ee185461485f115f9002e0cd8e31187a38f462782a1172a0a746098047013a074c5dd80a1057601ec37680f711f6002c5ea805303d6052c3a987550e361c7c3b08749034e02fc47c8e0d1902325422a8e28801723ec0cd8e31187a38f462782a1172a0a746098047013a028421582bb00f61bb400588f91902152c64a8dbb191236fc2738ddb0a0a31da6edc455070e015c1e587c70e2e1f84242866d192d36fe376820f0b1123e621586ed1bc2110421d8c7718d6322402b8457070206ac64a84730b16163c2c884e71b7d230642787c68357115c02b81ef017e1d143a487170e3e1f843e584830af20f2a005cc4f05422e540e98bbb01ee0aec03d86ed001632046f08441087631dc644805708ae06ac64a81ef034e1f5e05f876110a21d1a0d5c6ed1bc211cc2c585a507f1002e62782a1172a074c5dd80f708560aec03d86ed1c56322422a800b1c36325446087d70e421d8c0d5827f040e23e2460c07b0dde1bb4209840f04fe0e1c4608c770412376a005c1a70ec21d8c38d87210e8e1f5c05f800b081d38ae21586ed1b76110c64a8c6b1c1a07bc72348fb9c7a313c0cd86ed1c5632040718c891b763254724854b17aa1bdc37a86ed189e0b7406d8b6b031219dc47d4e2b9c760dc40668c4f08d238aa724c577015602a40cd8e31187a01ec37686a70d3a051c705814b0ea61c6c3b081a5034e09fc2a58c811bc231dc28884f515d5391e1c181a7081e1d8c41687d69c87037c7214e4580aa09640ff8779109e1dba721c1ff017e3906709876e9c7f1bbc37681ba9c7b1bd41be4e3b8d521a7402d805d065138e60a582591c6f1d5c416877e9c6b036c719c14b00c638be3a88e11909e1cba0cdc371033521be430883a90db037c70b419b9c6230f437789b113c60a0c436807b0336313c7088c8910de1bd437686a70d3a0df46dd80ef192a0334706846b1c2e31dc7178bd50a2213d44e54e318dde24b2717c0cf00b6313c70880d501b632245ca8b6b007a033424680a09c5b10ec2124e2b81c63222705c0f301f2382a714cdbb1911389e3ac822104b2389639187809c470b54194482390ae208a710c781017e1c8c3a64e1f8dde1bb470c492d85a20a520cdcc4f0dde066c05c80b101561bd437682df06fa1e4c3ca87170e361de43e3873d125a0a5470d8c3d192a11b42398c89190202dc614831b17aa07ac5f881bb039a073c5dd8b95085e00e404540b7817202dc70ec22104b124b605d80b9016e1bb44968bf103d607bc5ea8c950636163c61484e70a0a096463b8017079524b63768e1d1c36162c64a419b8dda032c16a82d11c3630a46278c3d192a08842c580b9016202ac3768e1d05be2fc43c981e30e2e30043c2820f050a06840cd892c9c3b1bbc37681bb037e083c0818c0103ca2f5270dc6ef0dda07cc0f78bd517e2386608181be9c2f0b7c05f8e158f26384e42787449c231bb407182df0f261c5c3a280bf08aa115c41b4e0f808a0272706c6ed08c6117c41bcc771bc23202394c729106d380e352869d1c05382e7038bf09c131be43538699077a1372703c6ef0dda06fa702c6a90d3a0ca2701c26b0c2d380637b86f506e219dc33f846f0cc508be35f83b70ae21372116c22d045e1ac2396c5750e5937fe108837c8e571cac4264dfd80e208440ca4dfb82b20ca26fcc19d038d1e7e42b879e825304a46fbc6c105d60c3a41ec6cf107937d6113802c9be71afc258852d0ae604ac26f483d8e1a37c23fdc83d0d291da63b487ef90921fba3fac0ef06f91d7e395875e8f6b1fec40387b48fd71fac43087f49be31aec36f4def841e16e23d0c8490f411f0e01380290b991cb6105809103b91c9e1688290874f1bcc42988590e5a1c9c3fa8815101a153c2ea85d70d0e0e1401d8603043a0e9a257c2cf05250e9e25484af074e00643e1884f0e29200e4238849100537b635e85e10e0a13726f5c2d1052537a628285030219379e2b682189bcb15bc10c4de3861603fc09d4de188e20e542144a8f8d820c32542ca85150f2a1c310862715212a1e54c8623151d2a165448a870c4a2a126efc2e11bbb1de4427879286a71bbc1a94ddb88ee14142c34dd9909e1eda6ebc0c5043137563e68dd3905a1d5a6e8c2ed0619373e064802c9b9b1ad42ed82298de620344248858844f089c11486b09b9711ec0664dc98ade11326e3c455090d37160758189043136f62a38dbb1b79370e07d813c8dc715bc228453f8a7e1b8a6e0c6ef14d536fe1e584830b5b1f1c287c84f0fc1142628786a10a1116ae2d685ab0e0d36f65b0854b16cd168610c87130b421c1a6dbc38f1b6d36ee2d38db988da162a6dbc43908d210826dac54f0de61fd46d9c86110a536c616982949b5f08ac14846378dd2102431b4dad908a202e42b880a8f1f1bcc3c7883910b536ae322856f0e0d36a637484090aa1127e247849f0199369e08581b895b3369c55a851715b1369e28d8521154d369625a84b70059368e3748579095a153a36ec6b30db9) (ReplayFast.packedGroup 6 0x1aa434e830d017e034c5fb89c506512a16376846108ca279e6228de11885271670f8bdf00b6376c7188c2b170e01dc3768dbb01de312c54288d388ce11a42358c45188618c41c3854b08290c363768e051c3e2f7c0f781e3189636ec5fb40d7982e376c7188c2b04420b2c02a82590efa1c7c3a48b8700ee035c22d80bf1c0a387c5ef81ef189601dc22d87810e461f3c3bd871b0faa00e42398477188a310c318842f070e104201cc45b00aa1bb42c784e70a0a310c2fe83d08013002c37c86f70dea1bb416a830d1bb63014004831b06fa00e45c38bc71c9e07cc71f81cd1896081c1078ba51b76162c0b18c4708e631142268631085e234a01cc6f506fa02ac163807b00ba1bb44e282a105be1e4c3ca87170e361e1439e89e71b7603bc5b180cd1c7e073423481c1010e001401c82870c622eaa4f3c6f70dea19ec4f389c78cd619a464349c58dea0df437b86ed16ea07ac0f98b77172638fc0e68dbb040e2dcc33d8b8f02c619ac490400980163014163807b061a376c71882d500ba1bb471e831b04d627140048b75138e0a745c08271169e397422d8467171e36ec5c949c796ea014c163807b0dda1a9c34e8e57171e36ec0778b93019a11a42358b8d1716144431884f5138d0026376800908a6116c23380cd01de085c2c58c84938b0b1c03d86f70dea1bb45c38bc7138a36ec33d8c4708b6398c5ae8271180e3134152866713cd27165e382c700f6312c2338e63138a2d72731c053006203440b58e12938b312c5e386f70d4e1a9434e869904e2301c2f18c4d054a276c2e98c4107d2310c28884f50bda2712004c07b054203540044e359bc231ca602c30d1bb638c40058c2b170a38d471e80d500ee0b04731831b178a002472e82a916b609c46024e35861a376c7188b851856002c37c86f70dea1bb418d8e3d178a38d40f98e3f039a30e4103820f174636ec2c581630cf630d4239866b089a30cc21788d49cc71bb422d8467186a36ec61c4e6181e603e47038bdc9cbf2f946f08be69cbb014c06d816b1cb702fc3a287490e2e1c7c39787551cb3018c001814a9caf038c22d8b989cab0b8c05f4e53810e0b7c728c73d17b321443ca4bc188d203321d9c3b3017d2e7e42187548e431d54203c8430e910ece3a58dd302950c3616a819b061a101c02e800b0dea03341be831b1c960ecc14d8720973302fc33582e38e9a0b8c534c7230f351c8622986f70dea1bbc3768721015602e471a8e4f05be1e4c38b882916c636ec23b84730cf62e640f58bcf179a19ac3188a6903422c0a5cccbe917ce2f9433586310c9a17b45f74b6396b22fb40f98bbc96b307ac0f78bd28e43114c37b86f50dda2d645ef8c2b178e03e43908de108d611dc622867b188e312c318854b1606199c626472180a6310c1388b5d189a05ac2f6814b0ea21d5c38b87210e5e1f340348b5f800e0f325accb5108a600245ac846b04e21d4a5acc0db0dee1bd4376827104d62d545af87530cee2da42348dbd0cd217b457e400985821bb416f8e170f26002402980570e2e2f145e587851bc20a1c3188bcc96a301e403d8bdc8ea7038c06d8b628767088c02386f70d521a9c35286990142383c187810d04aa373c1d985e0861b0b54203805d00161bdc37a86a90d320acc131831b061a066c1be80cd1c96383c5ac8753133e0c1c35486a7021a2e945cb8b99058207ac03c845300a603e470b80e301b62e7c35386a516a22eb401e846908d602846e78443073d1d4e5ec8bc10ea52d665ac8bc11c6a0a74727cbdf03d62f1a71acbdd03d62f125e0cbc103d62f625acc6f705661bd41be8e0f0d521a641868e3516b22f643a9c0790ea538d65ef8c07178e2e9407c8b9e9c1f074c7074b9f80a60c1c0b18331029638e43d24b59853a2f745e2805301f22d6404e802f008a00f45d18e3516b52d660e9820717460c1c0b188ba8ea7114c37b82b30d521a9c6038bc117b2301402980f916b2028404e842b03a604345cf8dcf02c60dfc20b814b18161d4c318871b1c9b1f542084b5980a600bc022803d173e2d6471ac1631c6938e642787509c27018c705c0bf1b7f384c3974b6b89ea054a3b1c82d0ec5101e3778b6a80171bdc377800b080e087416a82b316d708ac14c421d880e304c614821d00aa002c14d8b6b015602e47248c4e96d7313c2038c13185208746df800b05361bdc37786ed0d521a9c34e82bd05660b4414c8023004e381c5f880791c7238ac06f80e301b630046448b6b1b760fdc066832908d6382c283815c9c731bbc1688299004636fc22980cc9c570af402a8e169c370a6c16f4e119c221de2705c05502be06245ea8e0b03d638e2701c1eb0295101e70d8e2b1802392c5f8800b189e101c5b580db00a20ab461e82bb00f636fc14d83711c76380c066871708a61de470b8e1d03d630a418d8bd49c97073c71f4e0381b6325e3c982de82e700cc0b98062880f386c0058c4f04e230a41568c3d0442015402c82bb00f636fc14d86f70dea1a7434c82590ef21dec3c0824d0e2e1c6c3918c970dc219dc70187930f0e1f3c1438407150b0dc4066440780aa386c0058c4f055a30f415d829b08a60b7c0718c8908d211ac2468c8118ee2a1420385f10799392616f8ddd04b1391e42787789c5707dc71e4e2990a21d8270dc00b1bb71bdc37782b5056e0b4430a4dbf8016)) (q (ReplayFast.packedGroup 6 0x387c1608b8d17ce307c6058c7d00aa034c023846703de1dec3be871b0e3e1d843a4882b017e1934071827f158231e257ec4771cd92b063768de11c3e2f9c16080e908d6027473681c118fa119c0f780bf034a037c07b8bfd1c1e2eaa531cdbb06f91c8e0f181c3017e0224186c745109e1cea171c04901410ab601e809c81af1bbc53340a780122a1434e86a50c3e387c005803905821bdc37a86ef0dda029c6ed8e3116a2035c5c28c151862035423282ad16b601d4171867b186a19ac57e830d14c50b8e37c86f70dea1a9c34e869907e60fdc33b8c3b0dbe30dc26e86691582244c2928b34855b00c44e3806704b61cbc00b87170f8e0f3206bce1f014e376c004869d0d4a187c005803905820ab406b82e30e460a844ef4723950a2e0c5c58b4f01a611944e342e380ea2cba06bc6ed01be036c06a8b7d169e36ec06b42ad85c6038c06a8b8e814f002434e86a50c3e387c01c800b014e0ab45a88c650e461d4c17147238e462d562348e2c8e470b043768a610e46037c06d8b5716aa2d846de863115f52986230846518d91c8e54286ef0dda1c8c60e8be518da034c318877d14c22bec38f81a118d11c8e64580d30f02271c3918b610f9e234a645c6ef0dda2f6c60f8631070e298457d83cd03421c963e880bf0e4a1d3a4e3c7790f021c5c391872f0f9e271a632c009055a2a1434e86a50c3e387c0058039058230546188b5b08ca036c63280e91916032c7168c33070e0f343e387cf0e2e1c8c397878100ce001412d4c8b9c3e2f745a8805b019a11b412f8c390efa07bc638c71f18d31d2405f4c658dee1bd433d8b5e855b1bbc1688295055a09ca5afc75305821bbc3768b5117ba30c461a8b5b08ca19ac57e8a6303422c7e05f87450e921c5c38f872f0f96271e5af8066814f002434e86a50c3e387c00580390dee1bd403a80a7165e2c7c33d89c7166d310642187ca861b387c17287930e2e1d143bc80bf04be0c32606c2ad05292c7e03a80390012002c37b86f50dde0fcc1fb8677163e19a47338c3a963f1a7437a86990dbe1be435384dd0dee1a942f086ef12262c7c5608b350a4a30dc6478c6505a20a542e982ad18192cbe542869d0d4a187c16086f90dee1bd4353869905c60fcc1fb867709ba1b7c620866912262cbc5608b350f26149438b8c230ef2034a620ca8518ea31a461384650702034c1e68bff8f021ffc3e742e380f62a1434e86a50c3e0b0437b86f50cf602a417180d30ef21df438b871f0f261d24597866b18de2fa4642846503de02fa597c6ef165e298c13f82e085c701ec16086ef18422f6c612845b0cd607bc5978a63017e09fc1714a8580aa015c60e40a980f60b0437786ed0152116c3358b2f15fa298c13f82e10f261c5c3a28779017e034c186c1a117b502a63768c2118de034c2328bfe814f0394004869d0d4a187c005803905821bb405480af01be038c053830d150a308463780d317ff1e0439187cf079a0f441c384e718f211cc2c74a858dee1bd4376846d1b7619dc7168bff17fa19a43188b2e861b016c376830d08da36ec06682d117e90c3602d8c35184231bc16880cd08e6097c63c8781070e1c8c3e783cc814f038c05482c10dde035c18680a7150a30d461082d11703096c10d8298950b01d401e805b0dee1aa435386a50d3a1a641f983f70bc2141c0ae802701f6097c13a830f182a0ab412a430d8dde399c61c40d781c602a416080d7184a321406983f70ef2322c64987170db619a440d862a81af038c05482c10dea1a9c34e8699014e034c6108c1d07ee309c3708c230a0e1b6c2748ae481a7088412d40a781c602bc05487790f021c5c391881b0f9e029c63783f718e231d436d86690c55029e1e683d1070213a405383f307ee3192053cc6307ea320a01cc0090016305c02a82cb150a034c5c080a7019e393c70f8e6917be30ac1108279061a311c01c8c4b01ae096c3c087230f9e39ac62183cd07a20e042748c4107ea3122735cc1701ae1bb4352869d1bc2311430b86310a962bea01cc2cb00721f3c39187811c7900e65428055007211dc2398c43188a17f4469c38707990c3601e82211c3e2f7c165830d0ef61e0438d872311a61f3c625846d150a01543768e2d188a163c73684e7188617f41c383d2861b0b2c02a830c91a72a143c387d511a638b462286310a960a1c209829b08560282716c6ed1c5939960b5814a9c9f00247024c4d870e13d41e94b8181a6002460b800b1cca39a46158e6b01962e046268e4e9703088416580550dda387c5ef8b8104b617f46218de1188a18c47368c4b1cdf152c5834e6d8dda27125c0ce1f17be2a1416580550dda1df43c0871f0e461d243e780bf170207bc5fb8c4b1b7600e46234e6b8012305c00580d31cd230ac1108e65150a0b2c02a86ef0dda1aa4352869d1c76066c1948259019a387c3be8bdf0e3e1d2405f81ef189611dc239861f188631142fe863114c2068457d4e698dde399e1688295055a09d2732c6ef00f201ec5ef8c2b1c0e0b4472bc0270531393e54282cb00aa02fc3a4871f0efa38f602a86ef04b2387410d8c2b190f0b4414c4c4d9702393c602ce4b17ed2e060f181e517be387c5e349c58a0a163a186c25b01af17bc62640d38012002c06b8c47182e376c7188c2b04420b2c02a82590efa1c7c3a4877b0e361f545c38077150a) (ReplayFast.packedGroup 6 0x1ec03b807d17ea2e146198e2d1bc22d5427a85110b6a30d42cb88789d730b1415d8c3e9d6f184433141bd806200cc5c181bd17413ad6028803700c92d163768b449d670b3461e4eb19d2a1bd437b86650cee18446188c4318a20b1406d82e49d5f13d45254ead8b2e1222719c0511cb21ffc3c08259002600147194e5980a21cdc3ac8e589c1b119c7064eab817e0da43a58e41905a1eea603c0bf1c8208123c6c7ff0f1918563778c070c2a30aa753cea717e13aa602d84fd02b93a9e19f8c3c8fa31efc3e84ea58ffe1d92186c30d017d3a8e05f84890a1e1d12750cc2b067e30fa74fcc2703fd3a7602880d1010e019474dcbd90e7d3a6619f82849d2f01ec142417582ea05b45cb4e958dde3a3a749c05101b207940ff814b173e1dc20b8c6ed0dde06ec37c8e0701fa078403f8e1f171e2e5c0b88bbe9d231f2c1e647438f1a1ffc3a14e8f84560b3c14c4dbf8de6211442b885496af36fc0324b5396ae2efc0bd8b5296af05b40b48b569d1b0e1c1e5472b8e561fca3fbc8570fed211e42488469cdf1d3405f4e6997c2387c5e447ed977a39a45cb471790ae1fb21a3ce81068e30ec5ef8e6f17b60af402a87531bb600e470786ef1c76066c066847508de2f9c5f4807d01c61c5c16f8bdd0f2e0a64421821b0efa09626e0c26b06490d1e1a38dc09d070a2c3c48787108621443be879501a639862f58b4385ca199432c47b18cca196a1a3c6a90d3a3a0c70783471c3e0ca41358e6100710d1e1a387b110c2214c1ab8b430dca1bca741ce830d322f82745cc5308c23172744c6ef052e009c70343479d060d1a743c66b16793a1601b80669d070d84740c6f506ed1a6670f86a90d3a0c9a1a3c3570d321aa43728345068e0ba4518830f1cd20a6c37a8bdf05422ddc73dcb9b06f906f637686ef037939b637686ef006200cc5c48ba7037b03f40e881bc9c1f0b6401c4c3b9c3e1aa434e803905b239b41944b9b81ce383a5c7c16502c22e6c7258b72950b2f743188be68fb31bb437a86f71b7611ec73347539c6239bc01c82d91c761aa434e86f50dee0ca43a984790cbe09e41f6867e8ea7387c5a88e77150a30ec06780af01aa038c73d8e7f08ea11bc23d875318422e3c5f48c8518f231bc70e803d01420e1c2a5878108561ffc3ec840e9cff1a9434e8e7d8c36198a73dce73186939de15d82bd182930ee5428e1f16a21a9434e82df0f2e210c3be8c3b1c3a2f6c30d86631c9e11ec73b4c3b950a3054618825f0be230ea73cc00500cd39de0f78c249ceb03bc739c46f019939c623d858a9cdf00e416c8e6d84d63986700865a96d7014c61c8c311cc207cc5b54e6b870e00625a2c46308be2d12156c0e5055939a607e8e069ccf19fc32f4e4f8cb6198c33284531ca921be4378bbd03c62efa726c5a30a1938b63768c331bc230c26dec2d10dde0a5414d8e2a9b671bb4212843b085600c40444c9780aa387412f85fd1861322e05f8407880e387263ac8430ef931960b0814a984f1dc45ecc8430e65153602a854c96c305940ff4b4d8dda11842328b45983e378460e4b2f80a602fc390815295f71bb427384f50b1e3092442c8610f6110ee3768de1084a2e2c21d8c6e8e2f088414387850e2e325a437c1e503d62f5a329c78717b20b822fac1c1034d00e601c8e4e8a9b00cc031403980121bbc3298038814f307c2fe8c6c8073029c00480390a9a17d460f482b9ca2022a2fdc6ef0dda2c2c537827f034239522fac00900161bb46f08c1d0bda309a2a6c00b014e00e437685ef0a9a378463f454d801617f42f78c7485bb1bb45ed8be70bfa37845f240399c3e029c004800b00722f6c2f78bee8073002c16e80a7001200e4318882b184a2bf460e85f90be62d1431886ef15f615345a6833b14d500e600582dd0c62029c01c85fb0bea17f4442886f053e2bec2a68b2f169b1b9441d83411b812cbe5a48afd169920ee34a86f31b6620ea57dc6ed160d2b066378afd190921be2f785f50bf618c437b86ed0dca278c5838dc105660924126854d068208dc5188b270d72175c34a886f1011221600582dd0c6220ae3768e6e85bb387c5a880a7001600e416080090dda30545ee80550bfa30c46f08afd110a30cc61c846103de152c05f87450e2e1e4c172864b160d029e70f800b00720b0400486ed014e378457e82dd1056305461c8bdd1866119c43ecafd187207bc03e805510fa02fc442c0e301b630d41f68b5a90fb015438fc7490e3e1df412f482b8dde194e16882950532110e120827485bb029c57e8e1f001600e4160800905ba110c318882b17b6194c612482b80f6015411080d3050e1dec42887868ca7002c0048039014e0b7422186310dda1a9434e854b0c2e2bea221c07b15fa1bb46f08e1f17ce307c63e81ef08ce38ac07180db18f20fb45b042dd80f62bf43768de11c3e0b0414d829d05422214335866905ba110c5f38c1f18fa07bc02a80d308ce3882203c4070ef9110e37684610c62110c3298055165e21f2329c4610c62194c38f877d01a6309a38dc20f06f9194e4158652888701ec5c98c0f184a3214023805501d20284069842b08861dec633871b07063932442cafd1c3e0b0456084610c621934415871f0efa22146128b7d80aa034a442c6f70dea19dc37688851606034c597c54b17b52b06150829d053601ec57e86ed1bc2))) (q (q (ReplayFast.packedGroup 6 0x3cf20cdc05b018e1be437686f703560b140cd854b03de01e40288c7901ba116405f87450e92213c42187e10f961df473c8ec98cbe198c33285eb1d9231b475b80d3183d3b2622c80dd00a212242bc83d09cf301e42a58c7901ba07bc0288459017e1d2442187cb0e8e21443c387610e8a213c397805b018a11e46368723050a0a040d280f3002a000c735c3cb00ca2e36273815f02b91c8e0288e788503070437c86f705360a0404e80a30092111a140c6f90dee1bbc2268b8d010a28ea0d5c54b03de01e40d18f3b1c5a3cac39141a398f2116479440c78342068c14081ab1d92031c16c8e6b18b13b265e980791c0a3a546258c3901b605ac15d8e591cba1ffc229879b0cbe0c3633282e4835706740d0807900a23b240d5847f1e7e0ae416c82d31dbe30b476b8c3f01a200c4150830d010d3cfe0d5846f0dda197c79f84250852126c01280cc9e7f06ac23786630bd6152c14081a100f2311406d8e051d2a3adc6198c6d05763cb6231862e83573b2403c86f90dda1bdc7968475084a10a4215837f071e114403f8f3f05720b6476f81ab1e113cfe37b8f491e5b152c14081a100f23c4c63c84591c0a3a546228c331dd30aec72e4ec98a961bb4377833f1e5a008c01280c701920a64774428183460684028805b050239ac62c82d90636309479f846f0cbe198c33285eb1d92312a79fc2d900a21be437686f7190a037479c819b18f93ce6642807908aa3ce47a28c389e73321422a80791b7a312a735c0790dee1bbc19f8c391d2a0b4c14a8f3b0532309463e821b044a0b2460780351cd632142378f3e9cd7014406e84551c4202fc2f587470cc6214423c87191cd631ca140c05b00a21bb42a58f2d05023c2416c831b1e7211bc7a6865f0cc6378433285eb183e3114764c0db057a3b2279cc05b1e5a0a0478482d90a96068403c86f90dda1bdc79c8f43033711d42128429019a0e3c0cd84509e8731e422c8f469e730a0402d8f2d0a96068479c8f0708b23cec63c428180b63cb42a581a3033a068403c80510dda0f242318f431e9611fc2378f4d1dbe314c0688031084a10a4215837f01121cfc39e884310a21c743a38019050202fa7a6c46f0d4a1a7416c86630636186a7a5c1a10a96016c79683c908c63d0c03c86f90dda1bdc7a38475084a10a4215837f071e114403f8f4b05720b647978ede9e971bdc03c81a10a96118c7a38f4988ea1bd47334f4780a2314c63c80dd0636307c7a2c2c319153d0e02d86ed1e7211bc7998c33185a109416c865f1e83126c0664f3980b61be437686f71e7211d42128f3b085230b41c782d908a2066c0664f3980f238ae3778c3318a631e41688e95052a037460f829b1c563112796c54b034201e437b86ef067e3cb47838e9505a60a5414c821b044a3cec6368f3908d63cfe0668f3d81d20ada79dc6ef05a60a6401586ed08ea10a279cc05118da31e460f847901ba116416486631e6f17ac7104f2d867e152c0ce81a100f2014437683c908c61c8c795847f01de11bc7998c331e3e10940688031019a10ac04482b906193cae231854b00f21be437686f71e5211d42128429085600ac1bf838f08a23cb40738f2f019a0b4c61a4f2980a21bbc6198c791d2a0b4c06e8f288e47118c1e4854b00f201443768f2b08fe11bc7998c3317ea3c7c21280d9006210ac3918f35857e30aa799c46f0d4a1a7474a82d31cf93cae231854b00f21be437686f70dde3cac23a8425085210ac015837f071e114403f8f2d1e5e3c7c798c2d305313cbe03c81ab81ba06aa796c6ef05720afc14c8c2a9e5701443778bfd1866036474a82d31e530a6460f82250592302e6058ed1817e00d47684f279d6e310a792cc9509ea2f52791cb9316aa3212757c6ef1d5d3c865ca8b5519113b7e62c8c551712152c76f4f1f98722e1461a854b16aa30ca78ecc7717f6298422d81c308753c6e2068ef09e331bb43778f17867e294a78ac74f017d2c7e19f86ef163d3c4e5e9854b17993c465ea846117993c3e716846118793c167598f049e1b0144785c0bf0e9620b43dd8366906f1bb441b4f098dda314462c8de10a96314a783ce2d0a9630e2782cc2d058e3172781c42b08493c060b080649dff10ac2414efd82c2053277dc05102ca0532279c4f310753be601a80669def014401780669deb1a9c2bb869d0792144437686ef14a6292c2a58ef389ea2f32542c347150a2fc2778c63108293ace1628eb29ddf02fc776c745109e1cbc0288e849dd73a146334ee9885230ca773c5971d452c7e3188a6a881b0b1419f8015002e06b4206828a8c5f014458f44f789ea118c39283d089e303e42a5862f035a15f419e84f709e220ea772c4f5165d3a4e0b28e9294c3298463b845d19013b8e3a280be9dc31ccc421879705c93b7e5aa8c529dbb01440354edb9d720afc6164ed98442388272fc6ed08be118c72f4e15817e38541724ed78dda117c2318c531bc2314276aced505960b3460c4ed598520b2462e4e359c6a31f2769c0bf1da31d14427872f00cd13be277883a9d9f01e460d8b83006e070c0444a4d8c622932710ce2104b53b3619f83669d9705ac7194ec984be3b1e6ee82e49d8301447604ec597b21e5a705ce0b00d53b0e27385910b113b0601a80629d7f059406c82bd1c653af62f586629d77014403248798df21bb434e86f50d4e) (ReplayFast.packedGroup 6 0x1a74376819b1bc21a9430f8429071e109470681ef00f2014405f87450e96213c416872f0f7613cc2a4847f16aa0dac03c8051017e1d14427873b0dda1094215819d011a36cc5c185fd0e3d152637c86f50dee1bbc228867b01362e4c0ce8a6b14ce192c53744f380a23a14635438b83361bb419e80cb08520dfc212842b0572031c7838c3d1e5e13cc0688f1e867b066c0638e0d03de01e402886ed18161e2474a8f071d6602fc19e8db71dda30ba19ec5490a963a54706807903de014475980bf0e9620b43dd833d06cf3a547598366867b3a5461a8e0d00f207bc0288eb3017e1d2442187cb187a2d1c37286f50dee0cf419c838b0be617e434a883f1072209c33d8c2b0cd618e459e4c0b8dde033c06d80d101ba3c7c14c8023019a11a46234789818e0d8476a869d0dda066c6f086a50c3e38340f7807900a21bd437b86ef017e1d14427873b0f1213cc14a8299005610a42138469181606745358a670c9631fe33d8a6e98cf00c40454c0b88560a6c02880bf0e8a213c39d869d0d4a187c37a86f7011a2e2c04d867b172726244c2864b13012e2e5c18b8b11f317f431744f3818e383403c81ef06c23b5402880bf0e92210c3e5869d0dda066c6f086a50c3e152437286ef1e0e2d1c60a85fd14ce0cf419c838b80a20b8c1e8838b09e51e2603c86ed0dde30f414a8299053600ac1128427182610ac47c803501162e520cdc54b03362e4c2a587891866066c15c80c71c1a07bc03c8051067e311406d8f0a8f13031c706807903de066c15c80510a96311406d8e95183e320438f85ef18fd1c7e38f80be8337031c2a58c810f1230cc1638e0d03de01e4028819b181602fa0cdc0c70a9632043c48c33058e1d24421877d0336314c0cf8009183d066e3a5882d0f76066a3c4c0c70a96320470681ef00f21e24605c0db18892e4e7078c528f1301443778e950532307c11282cb1815067e0288e1c8337320416381ef1d99031e03c80510dda031c0cd819f1bc211d42128f3b085231cc2158c3906fe0e3c63380371d0632145aa8b9301a23b5c15c82d7189630941508221050a019c5ec87889daf11d43768429004a3b4676b865e9d0701e402880dd08ae3a0c15c82d918b207b47694e8388ae037432f86630cca17ac24285ad05c5067e0cd80c700f2014463e819f08de3b4415c82d705b20b4c6258c2518b230e406d822103da3b646398eeb08163a0a775c051017e1d1442783e50e5e3baa76cc45d1c4217c46494ed1833e11bc0cd8c7d018e01e40308c4b035630e476881ed16b2316418d82789da30aec06d86630bd601446458c731d6e309411080d31c421df420588430f120a2a645c0db08ba18ba0cfc19b18fa01e40288c8501ba11540cf82b905ae0b641698c2518b230e40f68c8a8347210c3be8e1c833f067c0d14e2b85ca377470e48d388aa014446942e380a20f320d1c65f0dea1bdc33f419f833631f4642845501ba0144062847918e60e1c0d18c59033e30e417180b916b20c6c6128c4b18c338743bc89c718b7213c2f58793181f0c3432d42e3833631f41c3845501ba031c03c805118b60f342f5865b0cca303c22a80bf0e8a1d1c42788510fc21e1c1714c5b98fa115406e807900a21f2c4218749017e303e15d8c4a833f1bbc64280dd00f2014474a8299184a086c1128c0f006a019c397884f0e2a00640cf8f388347066c23c8c73070e031422a80dd018e01e402881ed034630e416280bf0e8a1d1c3a4884f10a2210c3f087870f960f342f5865b0cca0b8e242842b081210b4217828918ce2e4c14d82e2834701443778e950532309411282c91da2303a0cdc07903de066c15c82d705b2068c7848c3f18323b6462d41a3834611fc0cd82d305ae0ae4065854b03de031c03c86ed18c237842128b5508520dfc7778ef5092e014432c85eb1e2638ac60e4f1380a2118c6388e909deb036c0688b869d2301447484eef8a9607bc03c80511e3e38b4068803108c63b4a630c2d305ae0ae40288c33188a307c06d822118fe3b6463683e518c200dc033872f109e1de412c4ed981b6118c2f8862e9c57088432c85eb04b61e6e3be88430f720d9a0d1c19b05b20ae4065854b0dda068c7848c5318aa1094214842b06fe3cba0d1c19b05ae0ae4065854b03de01e402886ed03461e6c6f08425085210ac1bf838f1c5617ac32c86651db2311c6378c6301b6118c7774ed983de01e402880dd08b23b2605f8745109e39e63f084849c5707bc03c8e2b188e31bc06d8f2c9c5707bc03c805101ba11647978ed918391e6e0288c79183e037422c8c8a8337152c0f7807900a2066c237865f0cc619942f581ab0e4630cc62280db05760b943cb879b10861ffc3be874d01a602fc60f84631d6e31b2391c6ed0e45066e37a86f71cce031c0cd8e2b0a9607bc03c847908ea31b47a18ef49c57152c0f786f50dee399c03c845308ea38aa0cdc28103351c8e21480251dad0a062378f2b019a017402f8e7e83571bbc14c80231cf1066e37b8f4903460b140cd854b03de031c03c80511e2631e407c80dd08b202fc3a287470e92213c42888430e5e1f843b087870f961df40d28ec918f20374062872305020a120d1c54b03de01e437681a3035611d401284288337016c0cd846f019a3cae1b086f501de0dea76bc6ed1e82109273cc6f70dde0a5414c80cd044a)) (q (ReplayFast.packedGroup 6 0x1e437686ef004610146f08473084a10a4215802b071e09845a68f3b052e0a6c5c188371886317c22d8037087620ac5c94b8388ca115c6358f2109e600dc74d808a969b1bb4239858b084a10147168457092a30d2130c6ed08e6163c2738429071e0dfc6f0836100a2098474a8f3b1daa02fc3a28749109e210c39787cb09e620fc6058c1c907f01441e542618dda11cc2c5859108520dfc212842b080a0144716862f0f8e1f2c42788430fc21d2424180bf186a0ae476b8eb2804707b401286ed04c220fc011846514c2116c2308f0f15fa31e474a8f111b762d345fe8ebf1889008e41f82cd03da009403c80510dda02fc3a28749109e210c3f087cb0eaa008c74a8c33170630c457e8477178a163c07c84e709f605340b68c3697073a5402886ed070e18bc2368c35185619ac2448ec3079518be02886ed1715008e41f80250c5e2e0c01281ed059a01e402880bf0e92210c3aa802317e701443768c1d15fa11dc5e1858f01f2139c27d814d02da308a011c2cd00a202fc3a488430eaa1d1442787930dda1bbc01180cb0b1e139c6058afd09f630345f98e1b052d2fce3a488430efa01445f94c0d80a231245e3816d02a1302e3a488430efa1d144278793059a01443778c4317260a6c14b8bf3843609625c9c2cd05bd008e37c86ed0dea1bdc377829505320a6c0118225056e2e4c23b858f0b1603340d584fb01ce16e25c9c745109e1e4c16682df18852e0e166807903da014405f874910861df41e48b81183e029c12f4b8180f2014405f874910861f2c376838717022e0c0658b8b8b1e139c1e54b838e8a213c39780510dde0a641128ef918052e061c38051017e1d2442187cb0dda1bbc2fe83d309ce163c065829904363882317c2cd00f207b402880bf0e92210c3e586ed186630545c08c3115fa11dc3178bc49703014437683870bfa0f4c46984e7186a11b42c7483f804a09841b086a90d3a30f46408e95107e29845aacafd065920fe61e8e9506c23b540f6807900a21bb405f87450e92213c421872f0f9617cc63b8afd08ee2f54317c58f01f2139c59745f3870e014437686ef0796019c2738031006a163c5ca8c1301963032130c1ed00f2014423d85f31d2a0b5c75b8c310c5e09843e588430e923cd405f45f38dda11ec2c781ed0bf617cc3178afd09f60d9c60a8c37178a1eee0b68e328c5f18bc6368c3108aa3ccc637462f8792117422b8c331e6631e22fdc2bf0592305a2f9c47b03da01e402880bf0e92210c3e5877d04c217cc61882db05a63af22f9c6ed08f6163c27381ed00f22bf41b380c717890d9e37a86f705a6197c0d5867e85b701443778c1d18620b4c5c042618dda11ec2c784e700a23a340cdc3c918663ccc79440c781f22cba012c0c7004a066c16d826100723162130c36700f207b419f826086cf034406e8f22867b1bd437b86ef08fe19ac63f42618dda378464a8c7308ca0b1c02880bf0e92210c3be82610e9620b43dd836684c332541638c7300a2098461242db818e009464a86ed03363784639846500f230e474a8c25059617f419e82db18b207b42f9433d804a0cf22f9c6ed1bc218bc639419b804a066c19ec0db1895066e0128c7d03363164063803885b701443778e9505a238c4612829905360b2c10d82590ef2213c3c982df1895066e01280c7192a118403c81ed00a2312c0cd86691925066e1668e14804b031c0cd833d004a17cc16d80d101ba002476f42db867a031c0cd80250be60e2c1638e0d03de01e402886ed017e1d143a4874d109e210c3ff873b0fc21f2c4178009187e3c241b58c5505b63b7a1b5c66b0c9e0144376836b0c9617ea1b5c0510dda0daa2fdc489090a15e421583cb06fe109a2f9c1ef00f20cfc2f9883e8bf31264066436b85c60f441bf85791dfe109a16dc2a108d23c0c6334025833617cc063819b067a009416d838b0dda032c214838f06fe0ae46f08e0d03de01e402880bf0e8a213c39787231e2617f47428c1a85b709f41b082da804b066c2f9833d018e0dac1c582c70dda066c6f08e0d03de01e402880bf0e8a1d2442788430e761df439185fb0bf22d546db8469084a10a4215802506fe033474880ef0bfa3b3c5f945fb9c1a01e40f7838b058e014405f874910861df413086f50dee11fc33d838b058e01e40288c170cd617ec59e4723807231422fcc2c700a23084130c2210bfa09821b5c0c70d3a1bb40cd8de10d4a187c19e81ef00f21bbc19f82c51706299c535864b14de1c8c1b580dd0bf11c8e2348722970720fc06880dd1e4120fe162836b9c1a3c3219ec0c7067a0dac2a4ce95001230b21b5c0c7067a0e2c70681ef00f20dac2a482b905a23c2460c8c3f0bfa036c317454986d6031c19e838b0336302c2a4878985820b2c60b45498dda1bbc14c802b084e10ac2148469052a0a6c34e8de10d4a187c70681ef00f2014405f8745109e1cec6338b8b088215222fccc210bfa31ba1c5c00b18b90dae376819b1bc2031c70681ef00f2014461e8c1505960e2c6058c7106d50e2e0638c3d182a0b2c783819b0dda032c212842908560dfc7978eee86d71df41658c96867b066c0638e0d03de01e402886ed067a032c15c8429071e0dac74a8c2f185600dc06d8ed286d7066c376833d019610a401582b90dde0e2c14b836b0be7036c06e8ef516aa311a1b5c29b018e) (ReplayFast.packedGroup 6 0x9437680a90b1e008c03c805118a22bf427d8bc918ae07ac0b68e0a814f009437680a90b1e139c2c5802300f2014406b80a7050a0e2c0048465187e0b1c0d082c103c605ec19ec0bf0e8a1d2442788430e5e1f2c032800707950a161e486ed004a162c2c7802300f21a7437a86f70d4e0b5c32f86630b5a17ac33f87d91dae168c39d850d1e9a30fc75c8c8b18a5029e06b80a90046009403c8051050a0e2c23280a70f121f2c4218749017e078c01c81a18dda0682142c0a90792035c19e828508ba0094376858b0046107c16c8c5518a61254212441f879239fa19ec6a50d3a0ae473e42c798aa168c62b428581ae0f2401286ed0152163c273807900a20a14144c0bf0e8a1d2442788430e5e1f2c14483ca850b008c01286ed03c639fc16c81a198aa36ec5fc40d78dda0094054858b0b22163c273802300f2014422b80d71d2a0a141c58009185a30fc163866b09121fa43df874f017e068419e428585ae107a06bc4570dda0094054858b0b22163c273802300f201443c2838b0f12035c0d080bf0a920a1206bc69d07921a9430f80d68f0b115c028841f05720b641698c2d1832088439f83cb06fe0e1c3918c528e7f1f1c3e7884f0ffe1f843c0848904b619942f586588e7706640f1886f06362fe22d6ce950dda162c2c7869d0d4e30d461685a30636143220fc4570cbe198c33285eb083d029e23283c90dda163c27380510b5a0dfc1c38723014e0f42391c6ed085118be71d80cc8b5b1194317441f87a216b4244428588ca0f2437687450e92213c42187e10f96120c1e583d108560dfc20f80a68153008c012847708f61c8c011802508f611b4054803918a902a6011802508f60e2c239846d0dea1bdc142867b015200246298c3f0c623a1a054c02508f611b437a86f70cf6008c1c58285058e11cc23b845300f2066402886a50d3a1bbc30f80a90c62152405f81a114d502a60288c45014e02a22a4c74910861f2c3a2884f0fc20144376838711a60f2c2fe84e7182e1624335840c850b009423d80230a92009423d846d0dea1bdc33d8023071611cc23b845301960664352869d0dde187c130829505360a040d080d781ae17f419e8c1685031e2403c805117022e64622426180a201846158c150bfa2d7a063c031070e10bc044873f0e7a210c42887cb0fc60982011c0250046022e06c80db01ba1bb45fb8dbb188d008e01286ed00460b1419f80c7080a3784239808b05020a1458f843b8dea1bdc23f845b106e0e9e16b8e66850b1bb4012847308520e3c6f08c5f1692162c2c8837f084a10ac202827d0aee01e40cc86f90dca1bdc3778c1d0e7619246218285087631bc03f82a11b760ad45fd81dd0386249a142c221006e0144033872f0e621ccc427885110861de43c287c50fca096c14582850752122c2e0829f0c420e9a39dc6ed08e6378420281990df21bbc41b845b087631bc03f8dbb1e3a07744af428181160094063847300461bd437b846508ae0a0439d82d71dae399a39dc6ed08e610a41c7858b084a125416280511842318c01b80670e5e213c3bc8e1c85031bb401284730b16109424a8c8881171bb401280c708e6162c2c8858f09ce10a41c7837f084a10ac6f08023058a07b403c8051017e1d143a4884f10861cec3f087cb107e317c01b8c43090610ec150808a818f008c0f6802500a21bb406384530b1e162c27385910502231c6368afd09f62f3463d80f902da05343a8884f0ede2b045c18c8108b631e46dd820517f92e0e16b8eb695832f341628e33183d231e0128023018e0a0419f845508161bb4229858b0b1e0d842bb86ed0dea1bbc58f84fb06f608546dd88c7158205b46414b1f86c21bb437a8c6f071336ec1bd42818dda114c2c5859103da014422e845718f236ec2d18bfd18f605ec0358c270409031e01182c503da009403c80510dda02fc3a488430eaa0a040638b1f18da2bf423b8bcd0b1e03e427384fb029a05b463d40c78502008c162807903da014405f874910861d543a2884f0f260d8401286ed0712163c2738b8317e62e4c0638c6d15fa2f325f9c2d70cbe3ac43314b838dda0e242c784e700a231dc5c184fb01f205340b68c9097271bb401283890b1616442c784e700460b1403c81ed00a202fc3a488430eaa1d1c42887870e8a213c3f0833f0aee2fcc110828b0812031c5c18b8b0cb219946e3849d15832b045e74b8b80a23cda5c1cc7715fa2f52063c1ed00f2031a5a5c59109050e2623b847b18ed0a0601182c500f207b402880bf0e92210c3e5874710a20cfc01285770dda1b941408b1f16962e0c2c784e707961e1c3b08079002a005c1c481a5050a0d7c6da4b8380460a0458f8649067e00942368c79067a31125a6c0510513001c0334281804a1bd437b8b4d0512320423d82d70cbe0a0433f4b4d80460b1403c81ed00a202fc3a488430efa2e0c70e8c1e881b1644244428980460b1403c81ed00a202fc3a488430f961d1c42887870ec21d1442787e10e5e0cfc01286ed081a2d3413083cb0856102421784e71dee0a242c7829b018a11ec0508b949707008c162807903da014405f874910861f2c3a388510f0e1d843a2884f0fc20cfc012840d169a0144376826107961024273828b0b1e088423d8c28969b01443768b8b105711b423d8c8884c3014437683cb1d86120a011c1ed004a)))) (q (q (q (ReplayFast.packedGroup 6 0x27421581c1082609fc0d44261804a029c03c8051057e02fc3a28747109e214439787610dca009405382bf043a0d9c130421d80f20144065847b08f20b8c60e8c51059202fc3a28749109e210c3c9877d043a17ac607421d983a014406982da814f008c37686ef188611e4045c3670be5009623f80230dda1a9434e86f50dee0f24012867b0116002410e861f09e2029c60b408b88fe1bd437b80250cf6008c1d38e950c2a022c0f684f10715022e01283a71d2a3c140118615011601e402886ed017e1d143a3884f10a21f843ea8715071630b433587d9090a3c0c6294715804a0e9c74a8f0500f2014405f874710a21d843a2884f0e5e008c23f86f50dee19ec30a828385061b9619f819a85071bb414143a788fe1bd437b80250cf6008c03c80511daa0e9c05f81ed071613c461f43a79daa11fc37a86f70cf61d143a4884f10861cbc3be80f7074e13c633584f0874f0144614828580ce001412c40f787921a74352861f0dda305c0538c4e804b022c23f86f50dee0a1423f808b00ca1bb401281ed05c6163c2c584e70b221e12032c6f50dee0e9a012c07900a2009475c80bf0e8a1d1c3a4884f10a2210c39787610efa066c19f8e1d1831005603c80511d7202fc3a488430f961d1c42887610e8a213c397827d00461bb43778ea110ea06b40798015000603e41e58065171a2f1a012c0f7004a17ec15e8c18804b03dc045807900a202fc1308f3b05a63af4012426180f2014405f8745109e1e4c60a8e6101ad03de61f8c2b1e760b4c531408b88fe008c37686f50dee022c74a80f7001219ec30a826103da0b8c1c58c2d08e619ac279cc530c622c0a130c02301163a5407b800908fe1bd437b867b0c2a3c1403c80510dda02fc3a28747109e2144397876109e6066c19f82610715066e011807900a2066a30ac6ed0dde17ce7508a5289e711fc37a86f70cf61bb46158283987a09863358b0a81ef022c23d80f705c60c6c5ac40f788ea11ec0458e9501960f2401180510dda1a7437786a704c20c6c288828101ee0aec2208ad10506291207bc07900a202fc3a488430f961d54372844101ee39745e940f781ee3bca220cc4b09ea2f1a140c3c9187230cc5e2838716d613d43ad87d10795098623a80cb08fe01e402886f50dee098475c8a4c84c311d40458e95019611fc03c80510dea1bdc6168c2b057e2932045c47f00461bd437b808b0cf60a0413081ed071613c43358441187d13c63768b0a8883014460b8b1f0bfa271a130c08b0072022c140826104fa0a0401184411e323062220c07900a202fc3a388510ec21d14427872f0046066406b80670bfa000c1c58ea703590a0676a87890439098637b80cb0dde066423f808b04c20a5414c8225056e0a6c01583c900f2014405f87450e92213c421872f0fc21f2c278844108fa0a042f98c8088831bb4213842b0882121433584f284c30f2434e86a50c3e1bd437b867b04c230f2278cc1711f2313a045c0cb00a211ec04580b903de309462584f118c230e2278c0cb0dde0a6414a80c984360a6c724408b88f601e4028808b0192309462582bd017e101c5a340c9819209f42788e770586305a278c0c90196022c23a807900a202fc3a488430efa2c7c07b819f183d03de03c8051017e1d2442187cb0e8e21443ea8023070e234c20a85eb1c9e09fc27840c98dde032c045847500f201445608299052a009c10d822505362d1c06482bd183e300c01a80670e5e1ccc42788430f8e1e5c46982e70bd61ec2064c0cb019201e40288c450c2a0e1c01a80670e5e213c3e387150796006427384f509d203dc5e38c49174a061c0ae4b4781961bbc56082950536014405f874910861df470b8b1f9c7a305a560c0511856305415e80bf01ae316c3a24a6388fe01e402886f50dee17ec526c0bf004a17ac33f865a924f11bc23c8c6e918f11ec2378c84907f1bb43778c73187232546f0833f149a31f23ecc3871de11b961e58015070e17d60a98bcc8afb1cbc03544f18dda1bbc52943399d2a017403c86ed0dca1bbc2be8a53160e15ec273833f067216442cb85931c5a2d1c2788bf5186e2f140c5815d043203cc2fa478b98a23c5c61842e383da07bc62c40258e92210c3e5874710a21d8446982e3004a314a3a7c2c31c391cee3e4840b90a21f52163cb4d081d0806376845908aa38d20cdc1ad0006019a06bc051017e1d14427872f00ce001471040a98092027a053c5fd1601022e354869d064900960f6802300f200541c381ad067e066a011c0250116009437a820100460b5400487d906f9008e1008e95014e02a401186ed18a230fc6f08b831db63a2c06b420184020b1c3248038858f080432480a700461bb4628874f1bc23a2a100c0250152008c1c582010a920a2e37686f514c50806012802301521bb42c7858b0e76029c2c884e700f2018460c8c5118aa30fc16381a11bc22bf41b38dbb1cee2d4c0f18c53179230b406b840b01f2088477d87510eae213c416876f0f1608040ce828a8e77029c37680250152162c2c780230e7620fc1c5845b001230fc16080d6907f1a743538b8318a20c6c297850c8e77008c39d838b08b600e43a7ced501ad1c8605f872102991cee23f80a90dea1bdc39d82b91ccd1cee01180a908fe029c376854918a2035c6f0845518a5152637a86f7050b0b6473340d7814e) (ReplayFast.packedGroup 6 0x9840cf8bc317422bec77e42618dda1bbc0df80fd1c3e2e8c5e2826118290c3610e80150dda2f7c5f382bf00fa0c3403282d70cc617ac64581e7050236ec5eb430d870e117400a8bdf057e036c3768bdb083e0b4c5ee8221061a163c2c586990a5e2faa34cc6ed0b1616442c784e7002a01441e587c70e7e213c5f4872f1b7601ac0bd8bd6861b00545ed841f05a62f74110845d00fa0afc06d8051050202fc71087450bd6213c32c87930619087634c821c8ec33ae476d8c2a804b00940288ba3080e2f123a3c02518422f3c5d6826182c2153210ec01508f60a04237802508f2114c06280cb00a22f7c5f38be917ca0afc03e8261043a10ac216842f0bd62f8c5bb804901420a6c727462f80a22f5461e8c2903e2389c31747338dda1bbc0df80fd01e6387c00a834700a201f4230863117462f140b0814b0eae20b43a580bf01b203445fa8e4b17091c9600a8a848e2b01ec59746e5819600541a386ed0dde11b4415847317d231e40df8631004e0a6461a462f80a22f546328bba8c2b2f345d585f380f600cc0b08e128b5b387c354869d065915f60f88bd5179a15ee3188bc48a9330047258b9489e713d477e441389ea3bf45d6440780663c021d3c3cb067323043974283802a1bb43778be1050630b2171c0150dda1bbc5f38c330507395c0df428183e207d45e98e1f17d9098603e8051043a02fc2f587450cb6213c3328e78843b014403e872511a5005600a81a7819e036c06e8e81188e00e40cdc2d908de18ba045ce290f91009606e80db188d005674080391d020054229802505b2198c32f86650116066c76b826b017a0a2c0d38201168a3092100c0511c55069e622845f1895066e00a8e8108a61522045c2d908a6066c0d3808b1dae30cc22f828b187106ae3768e3483531bb437a83891929069e22983668337311c61582d30355005674080150071022e61a82d1033500567408015004a0b6404582bb034e06a4237866304d63a0416c8025002a022c15d81a7035211bc32f866500f201441458c2503de38520d4c07918420c6c0328bcf124e231c07c81eb1dc9069e00a808b05763a0416c802500f2014470e87810ef21ffc427874d0f2602fc17281ef0cca231c32f408b9d020b641b08015004a01440cd846f1dae022c0d38eb7063616b41408c30834f00540128e8105b2066c237808b0cc617ac76b8c3300f2066402886a50d3a3054145861b1cee1c7c43e8b6283371bbc0288c351d2a38c414c8c210536086c15e8e4881ef0a5c14d8e548047014405f8745109e1e4c5c58b42802b0054011803881170b440d54023802a0094623807900a211bc16c81ab0cc630ac2f580231e4e305c14582c3189607bc38f402385b23b5c622846f0cc617ac02883c9070e3d341e68bc70f8e213c0b5857c802b008c03c8051187e07b40458c4f059a02fc3a388510ec21e1c3ea8015014e03dc74a8f1b185503de62780230dea1bdc33b86ed160e1a9434e8b0b0c96185c5804015987e07b4045802301ee3a5400a408b804a311c23780230dda1bbc0454015802a30aa012c6f50dee11fc012845308ae116c22a88370876152433f845704021aa434e8b5508aa115c22d883708a61964352869d0c35029e37689e6804b029c01c847f0dea1bdc053867b004606a427880a7034e3a54782807900a2008c012847f0dea1bdc33d81a9074e07b405f874710a21d843a2884f0e5e06640cd41a7850606a423f86f50dee029c33d802500461bb410e81a703da07ac13082e2834f029c76a807900a202fc3a2884f0f2606a40d382db8cd60b920d3c0a71daa01e402880bf0e8a213c3978025035220dc033807900a202fc3a388510faa1d84011802f000e000c018840f034e0b6c5ca842b03820a6c0524283835211fc37a86f7014e19ec012802305063a5478283a703da0ce21d3c6ed07163144616866b1bc213ca19cc07900a202fc3a5882d0ffa1d1c42887610e8a213c3978e95018a11fc37a86f7014e19ec012802303320e9c23b883f0672066a1d3c6ed0dde31dc618866b067e293a141c1a908fe1bd437b80a70cf60094011821d08ee0b8c3768023004a029c23f86f50dee19ec0d4821d1bc23b54065807900a21bbc141838b18a619ac5818e550c620a6c14a8c2c8507032c3778283052a0a6c16dc079058f014470b428380f2014405f874710a21d843a2884f0e5e11fc37a86f7014e19ec011828283373a9c0cd421d89e231da0d4c47f0dea1bdc053867b004a008c03c80510dda30fc6218c4f0c2a07b46f082cd188a02fc3a488430eaa087416d8c4b03520b1a16dc6ed0b1e141427384fb18190b1e0f6807900a20b3405f874d0ffe20bc3a5882d0ffa1d1c42887d50e8a213c39780230af6194424082c6843b3a5460b82cd03da008c03c80510dda1bbc0658299043638840d4cb070c962c2a053c02508fe01e40cc80a70352087474a8065063611ec23c8b6317963ba4618421d8352152403c805108f611e460e8c73057a07bc6de80bf080e30c20d4cc4308f21522053c02508fe008c37686ef014e3a5403284790f15029e01280a70dda08740d481ed03d60b8c6288261938a2f220d4c025014e0874011807900a21bb41308c51183237841b382bd18a630b405f82210e8e2e2c42886630cb21d843ea80c30cca395414d82a1053a2e2460480470142)) (q (ReplayFast.packedGroup 6 0x3784063805d1d2a1d8406980a7015602ec0f3828108e6163c2c58723084a1a64273837f0856387c5ef8be517e22f5c2d383cb17d21f1c28781a8814f1bb46f08405002a014434e86f50dee1bbc35380f7106e029c5f28e2d01b6387c0df807b005210a4213845308d211cc21580bf18de19ec0d585110e8a19ac278884f15de1f842bc848681ef1bb46f080510d3a1bbc353817101ee38fc0df8261005203cc07e8429084e114c2348473085614440ba819f037a02fc03d8077178a30e45c28e4b10f106f602887450e92213c42187e10eaa06a45e78413190906a63358484833f014461e8bd50be62eea0bac1c1002a0d1c6258bc708822e946158eaf0066058403d827f1d3a272c04d8b8681ef005402886ed17be2ef45a88bf101b6119405f87450e921d3442788430ffe1f843e5882f01ee1c8c1bf83cb09ce13d42c78bec82e300540288e1f17be2d445f880db08ca02fc3a287490e9a213c42187ff0e5e1f843e5882f01ee1c8c014837f071e2f8c01b8e6a81ef00545f8846517be036c37a86f708d211cc5f4867b17da0dac27840d380ba11d416b8ed100c9031e37680231bc2005402880c7015602ec14084730b1e1c8c34c84e706fe0e3c70f8be317ca00dc1d38066818f17ec37680231bc2101400a86ef018e029c5f28c1d01b6387c0df80fd083d031e01186a90d3a031c70f832c818f17ec0128405002a01445f88bdf17b60b7423280db01ae271c007825a804b1bb46f0801500a211d479d872300520e3c7038be317be2f945ed8bdd006e036c033872f109e1de406985f117dd008e00a83470046031c74a87251c3e15f401180c71d2a1c9437686ef037e03f41308e1f1d66009402886f501ee2f345d58c330066058403d8171017e114c21d8e0d18f20e2463e417180a22d5a07bc023018e3a5439286ed0dde06fc07e82611c3e3acc02886f500fa03dc05f845f08c2115464a8389191103de00a83471d2a08740288745109e1cbc07b8631080e2e8a07bc745109e1cbc02884071775031e0128023002a1be437686f50dee1bbc76a80c71c3e38fc0df80fd01ee07c40f38281178e2f545e58bcd177e11dc2c7858b1b76392c27d82090cf62f3c2268b7517a219ac217817511a903de01180251daa031c37686ef037e03f41308e1f0f0e008c76a8025018e03dc0b8845f08c211540d48c8882e33a2403e86ed0dde06fc07e80f304c2387c02880bf0e92210c3aa817100fa067a0b8c051178e31945d240f78dda1bbc0df80fd01e6387c399862e818f00545f8872517be2f9c5f28bdb00fa118406381f105022bf45de40c781b600541a380510dde02fc3a488430efa1c7c12c864b043603da058c0db00a20a12012c023002a0d1c0588e950e4a387c130857d0e4a1bb437781bf01fa387c75983c914c201440de80250c2a30ca012c6ed0dde06fc0798e1f1d660f2400a834700a21a74353807d043a02fc3a488430eaa00942c7858b09ce14342d2817102990096759805100fa02fc3a2884f0ede1cbc00a83471c3e087437686ef037e03f471f81c108da1b9401280c70c622e3c0ff8548837b1c9437686ef037e03f40798e1f0792298400a834700a206f403e80bf0e92210c3aa821d058e18c47928efd17750b1e0288ba309e630e210ec57b17a906f60288c33179a2eac63e807b02c213d439040b180463b542d680b0833f0a6c16340b187921a74352861f14c2005437686f50dee2fc45ef8be717b617f405881e705022f5c6dd867b17d219ac59b40b18bfa01f400a8bdf01b6035a011c0150dda1bbc10e819f0046017403282d717062f9471f81bf019a03f41b34023833e087400a86ed0dde008c70f8e3f037e070401080fd0e7e0b4c0de80b103e2079c1408699178e2e5c5e28bbf0b1e13ec0198e4b17a22dd40ba82a11d3906f610e819f0046387c71f82610dda1bbc0df802101fa1cfc16980f30bf601440de858f09ce0c3460a8bc31742307c03d8161029a1d443ab884f105a1cbc3a58747017d0c3610e86ed037a163c2c5819f0046387c71f82610dde06fc07e85fb0df21bd41868659083e13ec24e8dee861b087437681bd0b1e139c0cf80231c3e38fc13086ef037e008407e873f05a603cc2fd80510bd60c34069807b04421e045c587ff0e6e1d642fa87478dda1bd422a83890e8d06f610e819f0046387c71f82610dda1bbc0df802101fa1cfc16985fb00a21e1460a81bd17862e84612807b02c22d147094785843a067c0118e1f1c7e098437686ef037e008407e873f05a600a42fd830d083e1e2c3c487848f17196434e86f50dee1a9c1f1850b07d619fa3c4c22100f601442f58b8b01a6117c3c08bd3176a1ffc0b08e588e7f1bd437b865f019a0d9c33f441f97961cfc5d443678df2107a186cba30e7e2f12011c5fb002a1bb45ef8be717ca2f6c06d80230b1e141427d8bbd17d607c43dd4023802a0d9c5ee822100fa2f7c06d828117da397c011419f843a1be437686ef061a38fc0df802101fa067c03282d7019a107e07780e903c1067e10e83c9061a387c34c82610dda1bbc0df80fd0bf6107c169819f0f0f307c3c2cbcd17561cfe0b08e328d330054376869d0d4e07c40f38281177e163c2c585a50a19098606c80db180a3bd20cfc45d00fa17ec37686ef037e03f40798e1f00a202fc3a28749109e210c39787550efa) (ReplayFast.packedGroup 6 0x20363e883ca900f384412d41c383c6070a402c2eb151d1ffe23b81748ffb1ce42b084888ff7016c06647f381a200c475d47ed8a8e06b23f4c52b096208ba3efc38107951f2602d8208838700c40e1806286871f241a147dd84b6005c1e647db88f61f023ecc31f062e1ac2326c2bd0bde19a432647d585b2372a3e9c46d0b191ea63d484868f970ba41a147c9910a13c23e3c2bd0bde19a46ef825a8f8b13d40a947c185b219823dfc6fd06f91ef653482e48f770e340ba47b78bd605d23d8c22704a91eb671287371db91d562f8875516f91eae23581748f531dfc2ad83308f47127433f465385b2008a24bc4970cfd0a1e15d8653050d1e6e63a87e48f23009c082830f04a91e2e16c80cc8f1338e4220478788ae19ea3c2c2df0e9a1e5a3c0c0ef04311df67178eba8ef30e4c1c886b08ee73aec3b6ce2f08811dae1b987068ec3143c2f9859a834301140e981a08657057436a832486470c8c351832a8eaf097c3aacbff07991d4636d83348e9f390426e474d97b2019a035c05100d51d2e06f8e448e9301dc729474780aa388238fc0550e3d080615e82008e8b015c4e3473f80ee398a39ec07b1d311cce22c8eac8e630afc172472580fa1f62391c45f18991c762ba8de48e3315cc6f346f383ca3bea35dc1e51d7d14fe35d853e80cf0144033406980a201a231cc6e70c7118d637386348c671b9c319454f8dd2153a2ecc6b50bb1069603c81a484b3015412c428780f60a1a0d6c07903590f3e02b83ce879b015c1e6408780ee021a208c07d08210f2e02b83ca87a7015c1e943d180ae0f4212ec05504b9096e02a825a84bf015412f415380a6054a0a6c0530299053e029814e82a3014c0a8414b80a6052a207c07d081d023603b808c86131ae418444cf8d6e133a266c6b70999132e35b84ca882b01f420a43438dd60d0a2a8c6e90aa10d263758348868b1bac1a244c98d6e13222edc6b50bb5175635a85d48baf1ad42eb41ab8d7606aa372c8490ff51b8642488168dbf212440644f390ae13ca353c8570fb9006642180188d33210c40e469590861ea233dc84f1dc518be42788288c3f213c3e946158f821e8a2fdc7c10f2117d63e0876c8be7201c40245e9900e1fca2f3c8070fbd1796403876a8bc720e441345e1907220622d6c839101d15f643088208af7218440a45638f7e20c22b0c7bf0fd1157e3ff881e8abb1ffc3d6455b905a1eaa2a6c82d0ee5137e42884de8a9321443e2453390be1bca287c85d0de513ce42a86f289e3214c37944e590b61bca271c8590de51386420869480331c7400c44df8e320062031c0d900a2018a26ec33f03da0b141b1448780aa1d3a220c0f900a6380a21dc04b1bc5109e35e85e286231b0418843518dde0d4220fc6bf09bd104e376855c880f1bb42af43e38dda15821d3c6ed0ab5057602d815c87171af42f043898d7a17a21bfc6bd0bc90dae35e85e686cf1afc272434f8d7e13821a3c6bf09b90c4e35f84e2861f1b04187430d8d820c4a171c6bb0dc10b76377834e858f1bb42b1428b8d823742004c00916cd0a160048b64850700245ae428180122d6a130c009169d08760048b6884130b6473940639d3e018a0dec84f0f6e0da20d0c0e7013e02740d08218835714cc36686de834f037c16f41a38e260dda0d0c7131b5501ae06d806a833f169410c417580be0f8a0b9cb9f0f7105c63ff87bc82c3036c76540c98592015406440f79d4a1e02069c6ff06ed03260f6833f0f363872063c7bf0fb502fe01483c6805700ac1e340b782fa0812053c6f70dde23ec14a40898e9602fa032c46b0199009623680cc804711e40664015893a16e2004c025002a00240114025804630ec011801506363a5404486ed10de2d8c0328724802b029c01280a7011202ac05c8023002a01443778bdb17be02dc71882d101920a6205bc01517ce022405580b900461c945ee82d9040202dc33287810cbe196c3ff846f08f217ac3e78be911a62f92044c0230112031c004c0d30011031e0538089004b008c00a8bdb17be0af401280388113069c01180891d2a031c61d801517ba0aec5ef40c78046022437782d500ba014437686f5018e38fc0df80f306fa082c066845301ee02fc03d807d05c503de02887450e92213c421872f0eaa3994011831b002a01440b987ec818f008c044831b1d2a00545f3872516a22ef45ef8e5d08a611745c18be48113069c354869d0112031c70f8328818f00545ed82bd17bd022604480a79c3e3812044c01517be2f9c5ed808908be11545f6828b17d1022600a8be700fa008c02880bf1b7a1d240d18bdc8047005402886ed0dde008c5f08c3f1cd2387c0df8261004e00a407980fd0112314c6f08429084e3144065845308ea11a4239842b05060a64782838b18b201ec0f981bd017d022600a80231cd22f8437686ef037e03f45d3816104c239b41a3807d0112306474a8c2d0ec218c41c580a7018e07cc0f28c5917f2019623d8dbb00c9031e0288e12814f114c22e8b8318a1022603e8015004639a45f086ed0dde06fc07e8ba702c238fc0e082611cda153439888510e7a029c0f981e518b22fe40d08e4b171210bc04440a7804630fc00a8e6917c21bb437781bf01fa2e9c0b082610a9a1cbc42787510e8a0af403e80f300a202fc0a6845308be139c2c78c588047005402886ed0046))) (q (q (ReplayFast.packedGroup 6 0x28c2630c5210a4622e2043c2bf010d1e4607d87908e9303543a441a18dee06823d9c3570f650b6e07182da82c30af40b0420181b6080262fc3591bf12fde0f78bf697d71afc5f547a38e1e1e8a399c0e10e65317606f87308e4b1174392472380ae1c8a62dc56d1389302e2ba8c0a8e1718845af453f8e1614fa298c70b0a6131661678dae98af00f41fe4c558bfa0ce2629c2d301993146240859a989f08f41554c4d85e60c92625c52b068d20ae29a8508867b0cf400080111055312633d80110795311e06d8338988b1abc19442ed85da0d42621c381079d1d1607480a28cbb11d4169865c86730ce43a24c3f8096050a525c97306b2292a61ec3a5171930ee1ae835f133930e62b6841e986f1b243638b38986b2d7c2eb85bf151930ce2cc8488905303944144c318966104a617c6b10ef230b62e5802c895f08ac2574c2b85921c7a1d4c03b0ba60ea2614c4730ab2162a32dc03301b63aea32cc6590196196a613c66d1d45309628c851d0a3e2ada611c84904311d0e2fe8742984315d40f04c1f8ae20c4a60ec4a909912e0e5c1859e983715640dc4c198d560c4a60bc5f1057a037c42083d30022005c5fd4c1584421d1a5bec2c316f9304e65f843119491e360d9878c981f170c2134c0d8d561a7c286461d8b7a175230cc61d0d3e1862605c64501361142207c387081d302611e85da8673005c00283388e0f190c3834c05894e1322416c3811059300e12d8e3702a5300602e805904f11c36367870c97ff017c02e8bfd8b86186a41bc1e7106d2fee15e87468e8b1d1412d4bf985321e3617983508e9b15ac0f047438596096a3a0c74d0fc91cf606280c30cc506961c78420810f0cfc1508087034a000c0098742810f1d943b1878d0e821cf4002808697ef152c0d6474385761d0a5fac05303e639ba33ec39d0d61060e0c1815c8cf319e437e867c97e707c40a94bf18ad210642c24b898a5e16bc5c4849e941711d41ce842292cf13942f186328ff3178c3fc48b39166282c446811712cd282e089811911bd22ce4598947022a282a5ebc08506be2f5a5f7c6ef0e0d2fb636286dc97d712c45f4c6d50d611eae1ff87ab08052f9e2df85d48017002c16c865a97cb1a3c26285d897c7170c1c54be18daa141a5efc64b0b8218ca5eec64501360ad25edc3af078200b25ebc1cb0ed2133205fc01b017d2f5602480a48d971b2c3864807900e019a5e9c07504f52f462de86b510752f3e5e78cf3085a33ba5e7c42f0862351a5e6c4810ec11c3638682e28d9b2e0c2ce45318a621b325e5c3a50ba913862708bc98bd213225e3c57508992f1629d841e978701d40ca45f58ada14a44e345338a6617d40e44bbf8b7e175a5dec4a909952eee253851909952ed62df827f081218e25d6c4e50e5219ba3d9c27f069218d42f187b2975713942d685d49753178c31a486190c218d21a1c6eb06ae0d0a1bcc20706f11cae39584ca918f231c2714ba7968a13225d2c6b30dba21145d1c80b09e61a2c2eb434384fe0d0a118c23104661ac23fbcda30a3615e43fb88010b392e8622e838707a61cec20a4b998b4a16325cbc461070e17f41e94b95884610a42b48b54825b04b41864b93869a06da5c7c3d700592e2602d8b88971b16fc2ec4b8b885e10b466c482b90560f2a0b6cce102da33225c4c05f0a112e1e07780e719bd087e318821e8e870a843a14b85809605023a1c0870e863a5a5c1c5f30a1d03e616880cc81eb03d407c8cca8e43014c3904b81809e00b25bbc5c90da61ac25bac64501260ad25b5c4650bda0f325b4c34d0e4d2d9e1b682f305b92d962ba809b03c1150e2a1883c936327ec1ad89b096c708541be4b5f8b7a175a5aec4a70a2a132a5adc131061d2d662b6884896af15b41a34b558972104a0a2c0fd036d04fe0a2801b027d2d4e259822e96a312cc1a34b4f8dbe20925a4c63b0cfd2d1e07480a0968b17a428746cd8d9a37c25a1c5670966107a58fc571076e0c4a581c7171016175434784c895fb12cc1894afb84ea0b5c3314ad18daa1442560c2eb124d2a1636a832694c71c4433b4a61877a293e258834e949b0ef41b34a458e2616ba00ac70f0029279e27285e30c71271e258841e892f18f424b49c58a6e0d1a493c6d502b20c9a47dc71311f31b0438348d58e26083c1bc48d380ea100a463c7ef099521f6388837c8fc717d429945498a921f8a145c249051521e6124880490eb04d4189486f8b8e171401648618afa13c242fc4b3074d217634b870690b704ac20f48598a6e16ba42bcdbf0db9215617682dc90a70ba41a4443580fa01dc21a4851908e209221ac4810869213e2df863890931c4c383484389521542420c0550f9e31047128c69001e096a41fc07d08c219ea40fc0e70199155e2b483e28a07155c0f585028aaf155c69881f31aad155e0f881ed03ea34ca281c1ef03da350a068c0dd01a2036c67e4339879a0ce4033420d88ee140c40f8557041a161a41cc0ef004920de15f8362906300dc417c0db00cd20b601b83cd10570ce475d4829807a027a2c2c58509720e9a413c103036d2086322844e903f155c6d3481d818a030c32f45b78a8216c62db86ff0b61206625c85650afe0e9a40bc0fd039a06da40ac6db0c550a1e0db81bb02160e9a10fc29d043e0a1a306c6070c1a1ac2407c5cd0d610e5e1cc83970d61) (ReplayFast.packedGroup 6 0x274a130c283050209825f4c6eb0dce29aa529c6e90dd6294a3a9c6ed0a0212e45f442819c621d4c15082809e370e3c01649a586b60d544d24f1986ae0d544cf414d829a003433d4f178a4222f23e5c3550f953c4e0ae832898d71ae46354f1185b2198a77ecefd13d139e673c8a269e1f04a4175832b86560c8a784c56b098206c47848f0d9d3a0f8a784c56b1dd2104c21181b11b9d3c1e36985010d613c162598ee89e070ca4780c1070d613bfe28083249dfb2cfc13f8a7090871b544214ef9824200b2178c2ef05e200b2280c2f51df113e628084f90d613bee25c8ee89df30bdc0164ef78daa12f417b86b09deb15cc6d2802d0246107a779c09b178d3bc60ac83229ddf1abc1924eed91fe15e447a433d80ae0cf207fc0ff02021ac2775c2f7064920862ba88209dd315ac1d34e498d8a2b9a477c35b1c91238e47185170a4a23ba772c51f11c92a96565891f0a322bb24ddc9bb0a2e149444e49bb9376147c44d48e3954a147c4714ee3937e272428c88a69dbf1b1c5774edb93ba08f45164ed9893a19e276bc6e715913b566fd8a8e841f083c43e4ed193ca08f4519471b8e261c6a73fc0c50b1d36a6310864b05451fe63fc8da89543146c55042fb85e60bea5e2c12b1789179e28d89ca85f7179c5b384af05f60db473f8ecf840e0dd2766c6d10d6230b62e48c2c84cb172c132861a9d93145c56e4ec38a3e242a3bbc5610eed125e38884969d7f14ac4e34dfb8486093c0164d578da609ac2e483d90c3530f636a8dfa96ef0e946e58c3c854f12ec5bb42a38d6a0a8c27984f11aae20cc2be8671053a18d2151c2a71066202c4118bbf054618d267eccfd0c693af6071866b0582395275cc23d13913ade25086789d671b746d68bbe91d7149428b88ea886f1b9c21b42fb804e0bea610c0971841387e2528e1e8e13081c1be4437881210da171c70905c52e0e2408b82969f08dc54742a78b7e19c414f82a7169e18d62df86349d0f3a1c1f142298dce08a45f34ba989ca16fc5d445f987760ff2246c48d0bf13ac63fc86329c071ad47014eaf872e05d264ac6b51aad30761d28c1d192a176a756c50b0a1a11dc2c5439f89760f5c1cf4ea788e61092752c4bb0d6101260ed804903bd3a8e1e0837e9d430ee422341b3836631b274fc6e7167d3a7623984229d37170c1bf4e99840e21f274ac6d31d293a5e31d8c0e9d2b0f7c30d41db83b6077c07380a09d231a1c5d34e538dce394a746c25307112ab637486e715593a2e1ad84f29d132ae429388e89d0f11cc2c64e8580b601640c94e8386da0dd273fc36d02ba0c8a73ec5c10c9618d273cca1d0af2286273bce771162147c5094e778a4e146c4574e6d85f20d421a9c8a70a3a272217dc1af06a50be617c82fb005939ae37486e7160939a6129837e9ccf0e3c2114c4b896215cc6254e658962312a731c32f1151398619788d89cbf15cc095853b06cd395e369826b0b86185a6e0c6d31b8131361b68c4c97c719045f142dd85e60b722f3c36d16ce1b542f34e538dd22c1a727c2ad07f9392e0428b7e9c9308f46e64e45833231b20dcc1cd037138863778e209c831e8471fc691061138f61ad89e89c770d6c49c42dd8bce0b7271bc6d30b961ac271ac1d106250d4e1a98deb06a138b61ae835b126138ae03a83fc9c4f36b436e4e2185e62faa42bc6b310ad387e3d086df0612385c2ec4e1d8b8e09142134e1b8d8a2a4a70bc3a1021e0c4a617c6d3185d38562b384b3009e384e02583129c1f14ac5f0436f86de0dda5e4cbc91021383611e89b68fd70e943f54e0b874a2e9a41dc10f06110c06287883b0bd20c042654e07874a2c0a3c7c36d04d61e3a701c35b1c05381603a84009c0708f46ab4df9822a22ea6f8c55f0f9d372e6e588109bdf1b4c1944c8189722f825d3c6b7174d279e5b3836d0bcd1b3e64083088bcf12bc6264437874a1adc28784e313ce179c36f8437054a30f233ec39b0cf90b8e36782e295ab145c2908ad498db0bcc636478f8da63132155c0850f1e0aaa023c047013d377e6ef83089bcf11a42d74de584d6186a6f1c24d0565377e34984cc9ba303a404f4dcb8bd2133a1cec39d0b99371e13d8dbd90520ada6dac7111b5d36ce15b882904f136be1b68376968b2d142674c05874a30126d5c39508e2108a6d1c3f9008610024b8c51712e1355e37385bf1a8f08a42eb49678dce16fc4b3485197be21446484d43865e243a2cec59d1007200c36e4d33805210a2698c571078621d267ec8250dbe2f9a679c0fd027533be2b883b7045e0c4c29d813a8f6b1ed41a4484f8bc6213a65fc1bf03bd329625d802c98cf133c264830717c920ae0ac882a9297319c4a54c97899a32562f48810846708cc112842699270d744c24c918c4a2fb2645c6ab0d3e141a5f1c3b917c532261d0838a990b0c9c641c1030371320634984ca98ff1f8c0e54c7d849a0e2263dc119022e224a421c4bd0d611fae25488430fd6132263cc0fb065131de25e815b15a131ce0718ec898e31c441bb485386aa214a372c64b158918e637288250c7131be36e86c7143131b61b68350893312640784c6b8d661adc507495386aa0d744a9495f86aa0d744af4c6786aa0d744ac49f7929a0d644fb4b4f969e175a632c8450db927d60fb837491b7146c46d49e78dce16fc4f3494b93ea0d644a54c638dce)) (q (ReplayFast.packedGroup 6 0x3c43ea8cd70d760f6466445558002003c40341a58bd611dc02f861119a20af474e8839019a337c0758c990aaa069466e455580fa115406b41a581d632643088cd10bd62dcc5b7855519ae0f640d28cd91f02384441843d987b20f7c30385eb00be3e04723872f1dba019c0af802f02ba041c783455587be03ac23b8b7316de2e6473f84030aaa069418b860c82c305846644e9d99ca184466882bd0bd60b4c669807b04422df43a387830ac211dc1ef858d0b22169c66f866d08aa122c66e84c3885636aa21fc0ab03e233242828f6902be06241ddcedd193106961c68cc91d3a06943088cd119aa0af45b98b6f087e10e466f80e30ed6335c0f8861119a20f9c1c78b7316de130c1dd8e9c89873f5c1f48c988777181c02f838f07760edc1ef8f07020e15542614fd7999205b47194fd599ca3f4e16d85ed058219ac22b87930c5e19427e8ccd5058219ac0718ce50f7a2d363e78737169a2daa770cee100cd3f3e22b846519be339c3ea8a0b093620727e6c66919a91ff62fe838108ca0f4a0f0c45b01ba19ac3fe8edc811f023c0f0485b883e216c0a24fcb8cfe03b413d4f5f951e37dc025813c9e9f243c4be8abd14be1da457c4d398a4a149c5584bc38a6a2f0a676c5bd1ebd2d864f489d50a42270206cc0d916c133a667482a5053a33b2674cce9054234e24dec9bd1e9d3f262a988e89eb714045424df98daa142a44dc89b1bf224ac08b89249bf3044c08a89909137226c44381191129348e01b8772886337e4691843119bd37e6219842d19b91d0606e874118f530ce22b8c32828701340a14c7b885a3d6a2a9cc7b1bf2254221ec109036d069621e855303493f1e10a83749f0f01d464e4eb187723e1a65ac4810b3d327e25385170995005629b801498bf0ef473247e38fc6317a2a7c4091d62153a4b3c6b512cd3276135827896931c445a44c9b993a32d464d829d193d32d615082a519693f161fa83889973333c2e98cd8996716342b283e28e471b4c135861b0d5a0c92045c72301162fda64ecc9d19660aa465c4fc38c820e2a0abc11f02ae14b40c94fc1805212fc0db85569f7f389c5f34581883216041d34fbd86be13ca7dbcfb7141d180e3858603046e095c1394fbb88f21fea6f2c32f11e91a5e34d869707be37927dcc6fb0e0219fa717ce2f029d3ede1d28a009f6b0f6c2864fb38ab2161a7d7c3070e151c0e38186fb1f5e03325d5c5bd17553ec610a887c9f5f160c5c44ab39566149c4704fad8a4214944814fab92da045c4a74fa98a4214944834fa7959618845614fa5840e065a7d1c26704f13e8608b891e922b245408b8a2c9e9b05c41b44eed9dda242a1a4c2e904fe0d225efc64b1e9a2f7a1cdc39b0aaa10a27cfc1450aad3e765818c649f3701140524f9997fe0c927cbc24d1f2b190c2134f9381d60862794cf29005930be2808c2e9f23036c3368f6a9d8b3b147604f8f89623a5e36a81590a1903962b98e96807b00f40724f8d8bea15b42948f8b809a0d1a7c4c47b1ef13e1e32083889f0b15cc1894f8385a639d2572cae5122a14645614f818592097a777c6a11ddd1d5e2f88f6287c317c4164875684cb1b4413283e100593dfe2328c549efb09ac13a4f7b8ae20d9a2d9c5af01de16ca7bcc2d90cbd3dde07f813a834b11cc0d24f7585420aec16f4ec59d8a0b7a7b9c36113e93dc629b8c389ccf11a47334f6f94d231727b6c31b06e93dae15d82e49ed3040c0ae403f807e05027b3c471072a05d27b2c2eb00960c3a7b1c841079a3d8600880170e8d166e233845b0b353d7e31186049ebb18fc1594de78b02379c1d3404f82b20652015c04f005609527adc45509093d6602782549eaf0bc4016811d061d3d562b6849d0e1e21621f0c5c907c2186a7a9c627174b1ad45d286850d06351a7a8c1310a760d3a4dec9bd113e148444d4f4f937e274c29188a6937b149c29289bc9dc726ec7714f4d885a19ba7a5c26b06453a5e6d2834695f7094440246778e223a5c33f867708de2bea79cc5bf0b5a178c79c85d69e93013c78d4ba98d6a2ea2623c2bd188d3d1e41c846b0a0d0a3614682fa9e8b03bc5e041a981c606a2769c0511da50ea621683a8804b03b402c80249e870b3c0664f4188ba0e1c1e547c583e61f12618c5671861216e2b9885a978b15cc5e2434585d20d541a24f3f8d5a1a7c1944f3d8dd6215a79dc4a70e571cac36e4f398c6a08dc13e82b2983318fc5314bf9813e0ada5b1c64318320daa118c2d304622fe20d0c70103410b6e16082da9043026c41042838aca0a0a123c643048d2d462b38b50830703ec0c143b380a60eca3a5c71316c5112e15e874a8893112c38284489e6f0afc7378a690e613cd60208df497471ad45d14f33822a231a797c6c70a3e1b72796c38b1c3a2f6a795c6eb06b213ca3b4c4a9022a132c3b48c5e9cd301d40ac853503252ffe17b82f50da62ffc2e18d5717b639a42804c0d82b63032794c50110853c9e0aa83289e4b1a84351810c81cb039405043b58b8a0ed41c5408781aa021a2c2c56b0b093c8e356869f064d183e30786b08b0b16140664f2184160df278fc4b3096e06fa123c5c7048e109a119c23305313c760f081dd01fa2e12752c04d028139b601681af1cd9392636a8ea49c6330dc7244a7386862ba231bc27f0c6d0d4e2938a72850715fc5aa428186a6) (q (ReplayFast.packedGroup 6 0x3354071866d0e623774243421b87ea338467283f307d2337c0088cda815b33946688ce70bde0b2c6f88b6b19c2335436d862b1036391c7c0825b015a086c66b4b6b99ca0fdc1f78cdf16d6336a6f8cfcd19c932e61f68cde8d33088415e8ce502be09643bf855b0ea1122616a80eb00b209c46678cd519ca12240668cdb0d3211bc66f83a987520044733469980b2339c5b585ed0cd2337c41c83f708d2338c6708cdd0db613a47a08df10c5518b673a8ce70cd237aa244c05901d60b54066846b19be11e4673866708ee338c2298cd501c63b8436d859309121f9434c862d04e20fa465c4ee787d6337a72cc1f1057e0fbc64c80db02d63d3472c4c5388f203ac02c8c529dc30fbc67046538be217bc66d865319cd02b6056825e980707c40298c0318d22cbc63a801304b5300e006800f18050b6e16a82db19a131ce3358c729d8f07940f38eb599920c6c66b4843820a3c02206c40d0b190eee5b98b6f0212210c079814709ce0b5402e869f0c123ad40a78dd30e6a0eec63b8ec18e7a1f521ddc479019a01cc06783ba9d6b33240b7816702d633846668c990ac603ac011851082a338e418d8cc902d6054274ec50519c532ce22c8ee6982b32cc2c747ad9d9633420a6c7e50fc22e7c0a643cb8636305466440b399c60f2c2748ce1031633340f48e4700e2014406780b319ae0c6c668844b0cf6003c12c40b383d23764038815502be014406780b3034a3352059c07901660004665836300c60cdc1f8c1c1036d0f2e6718071118208446668061032e057c06783cb000e0e0475d8cd90e6a15343d683f119bd1eb60f4815f0b2e08120d2c1e7057e19ea0c4c07b058a31a2038c05b02be114c0368c99031201c40d28cdb08ca3b047638ce6834b016c0ac806d031201c464c80af08a6057c0d28f670f76337466c84611d6a0334673872f05ae0b4c7238cd10b4f121c66941a580b605640368189032e063466f8c99015e057c0d28ce708c2119c66e8ce30b4e20e41378cd0834b17ac7c1861119a633443d68b7c831b02bc05d81a4831301b464c80af017a05640af818919be115c22a845b19b6337467383e71ece33642f586111d6a3a74668418988a605641f58cdb08c60624671406d831a01b22d3c15f02b23b8467180611dfe169c66d4eff80c2114c23f815902be3bfc0c481969dff016c5c38ec08b4f057c0ac8ee119c6114c1f581970b4e1632770c0af017a119c2318ce719b63d9c1f685eb0c220f9464c8cd119b23ad474ece1104bd112e15e8cd48313168c2c6406d831201b466f844b19ae0fb466d846507a30f4416c8ce680db056402d845708aa116c66d8cdd19ce0e547b38e9d0da618440368efe80e305647708071032d3b8605780bb170e069622b845508b2116c66a8cdb19ba338c67381a51ecd112e22580ed032d112e22581969d8302bc05e845308ca339c06682d319a608843d68258889733340aa805b02be02ec22983ed19b61174231846519ba338c67380cd05ae0b4c6688cd319aa08842258c1b8192070460d8cca9d3b116422d8ce319ce01c43ea4b818ef22e0240ac05d16e62dbc7608ebb199e00bc1118037005a1de466c475582be05fc7548ce08ac7016407583f519b20fbc1fb8cdb19be0e0422b8ce516d611ec06682b905a60b5c669875519a11526670818d1d510f46231856319c50ea61c0845716d6174c66a80e30cda0f442f88cd105ae205423a8cdd18f615241d4481581d60164066462981ba019a1e8c629079900460758059102a004400b838719ba2dac74e847507a217c4763ccd105ae03321e8c0eb00b2115c1e884e709da13a46648ce303123da43fd87d519960b5c66a8cd703da33440718bfa96d7339c7e98cd4902b3b1c67385ed16d6199c3e7855f8abe2052763c0eb08ae3a741e683cb0be213b42748cd11992338c16b847b0ff53a7607580590f9e389474e8c410fca115c23d8ce30b26335475ec0e30cda122274ec0cd05720b4c16b8cd319a208842f8825a9ccf33841fa8cd89bd717b465c8b6b0c5337c4314439b88e60e6a60ac1670881201e03d8c148f8f01ec03e8cd319ba11a407c464d99ca19a42fe846507ee338436d862b10362304723864c85b71f1c3cb82da8f8f17f42328c4118ea19361e68607802e1d0a21cc4391ccd158e22b802519bd0b8605585ef16fa1e0c2b1864d0c6233743038de0843719a42f782bd00aa086c0078017000a088466982d105260a6414d834d05c2332c3cb8c4117b22dac0338cdb19321f1c671846703de19423e3c05f05a211dc01280f919be03ac22d8ebd03c63332326c669057a193422d846719be338c3e380050442334c16880251dc232623e3c6690bde0af4763825a852b19a42f7865100f601e40078cd319961f1c1a682d105360a52328c2bd00aa1d1c72a821b04420a6c6f58cd28c0f06a423f8607170e33340f181e90ca1181e238805f0bde03e46698b7d1c8e1cbc6d5843919b220c41f68c98835317bc05d8cdf1fa6336c02f8471072a37844038cd70c0e03e46698b7d0f0615840d4842b0845201e0fa81ed0ca3338c2ac8cca8c0f19a415e82570c0e332c0f18ccd01d609e2303c5ef0176156467181f303d23324666810304162e4c6698b7d0f06158c32843d999be17ac15e855500c22dcc5b780d708ae116c22c8cdb19ce338c02f81a5199a) (ReplayFast.packedGroup 6 0x332c045845d1ec6078c6668011067232620dec07903de1c7a06dc02319a2036c0de8cd308a601540818ccb00f2022c0ec8cdb08ee11c423c8ce319ba339c0f7854b107e18c478a872f018e10520ecc02319a2036c0de8cd30442114c02a8103199601e404580f316da2dc40ec8ce708f611d46718cdd03de022463487470ec631042fb85ff17ee3d0419d834109dd076611084530206332c04587430bfa1e0c40387d103de0f34671838708e6337206dc0230206041c06e869919be11b423482c703b2036c64c41d99996037466f846919ba11b4671854b08d6339c00881d90c3200446668cd101ba337c2358cdb0bfa25d40fe848f15e506f6229802319a2040c665808b037a07bc0f18ce3199a11ec23b801119ce336c62a8c98837b114c0118cd100aa040c6658079011602247378c690ec63894620860f19ce06f42388cdb0bfa181c1e6c453079906f60818ccb00f2022c229802319a2015404487630c1e339c6348c4101e6009c66e8299066e2fdc671847719b617f40de441588a610541c3838319b633641f483e719320e061c08edc8c1f03cc013847b08ea338c66e84e917ed182e0818ccb020a03cc01383610c1619843b1860f08f611d43a78ce28c1f19843b1860b0d32040c6658361004633440838105004e2dcc5b787670bd6183466d860f0edf07b404580f300520cfc403876d835a11742a3842919b91d9e331860a8e9f33745fb833f0c1d0fc61f881c88e6314140e44661820a182c0818ccb03da01e4045802319a2015434c808908a61e643bf8361004e335417286650cc217ac5be860e8d33008406780dd019a11bc66f460f8c1e334a305cce700463344305865d8bde3392329c1050206119c232846119c6336c66e8de91ecd182e0818ccb06c2008c6688105004e183c3058cd28c2700a4010845308b6108c2468cde8c1f0d4414c460b96fa1d3c3bf402384d6008a1b4ce6f06c705c426e40238c16336c0818ccb020e00841b180cf01ba033466f846908de11b466e82c719ce338c2a5802316010d8e3058cdb00ae040c665831b19ae07b403c808b06d2339c3078cdf08ae39bc0b881ed0116009c26e836319a60cdc798460f8206332c18d8cd70c16336c1b48ce7004239d47b6436980ae07b403c808b08ca39bc0b881ed01160da2305c10319960c6c66b81ed020a041c5b98b6f06421ac40ad8079011600a43058f6702ea3374229846b08ee337c67182c701ba152c43f8eaa8c13182c30986b081b7036c66a44e9866e0a6217cca6904b9054e3e2814b02a6338c27384ed0b1a33842d283a8858b337c5c380ed199a32640b28edc846300d43be814a8117022c67382c119a906261188152811703cc045847908f611d466d8ce319ba062466484f50f8a08c66ea8f40831313a45b98b6f0206041c190831b19ae08c4162408b8572009c04582990311022e15c802109d200a400d8b7316de0be404586630c12183a045c029066e13a415c80f3020e130408584bd199210a46658cdd0cc617ac3088cdb0116163c67144e9889633421f8c47517290e060bf8ce080c705940f280f3000603d41f88062858b0b1466942cd88b60b3463440b78fa233642cc80dd0916336c02b845718660e043ef86650cd60f342748ce70bd6338c32e87db19a6335c03d81e7034a1dbc05b44c39d7a3392245c59901ba339433684c3091518b606e847f19ba10c422a84828c5705a467040e18eda3b7206ec0dd01c215722b1c29908520cdc3f640df81be036c2aecccd0022326212ec2c104b9122606d82bf1d8a0d8c14d829d19a60cdc62c43e182d632621d4c16719990d9622c8ed285c3119422d8ee719b50b2e2338ce519aa0b0433480df0f7a2fd212ec66905c9086e1f28cd883ff017c06680f905aa334c6688cd500f6088432980db05c22fea0e4c47902e9062666982bb19a9032666c83811bd502b67ea8cd4804717b4672401380ae004466681e502ce115c0708013015a1d645cf81710aba1dc40c4833103fe0c0c0648079004506f61c383cc819307243b3888510a60d92056c011199a079402b814b001a008e04482bf19a9004e0088ccd01c2059c0f28b6d16e2374c2a6855b088207fc198835d0a65004610d801104ce004c66d8ce504e2333c1d48cdf19aa016466c83810c59004e66a80eb0022004c011821b0912335c0568ce519ce19a415f8cd908a611dc235847119c6337c33c8cdd089210c40fa807d10ee31ca056c01101d6016413380cc80470b5c7dd40138022122466b8cc903e2004c67382cd004606f43d240238022122466b8ce519aa3964670816f0ea1004e00880eb00b20b5c01140118022338400983ef19b5004e0088ce10ac6338c1fa8cd9015a334467280eb00b217c41c08463079a1f3c6208e250fca2df466982d3002633243fd8e7508ea337c66e8cd501c619b463d401399a233942f8801119c20fd466c83810ac6338c23183cd0f9e38943e68dd304ba004c3e24011815a334467280eb00b2086c66c801119be11bc1658cdb0702032466980f905a6335c41c8ce308c60f82064ccd119ca0b2c66d85f1015a004466f821b19b2016473a82d919ae335434c862b16fa33243c187d11886139c7b480c9199518ae24387830fa213b462142cb997200460568ce501d601640088cdb08f2314c66980cd015a334467282d919ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32640088ccd03ca07f4673814f076507f605580ad19b506d60558cdb004633242768ce109ce06640828ce30212022c07981b50766079466681ef1fa2339a0f7c47b173106f62398fb2836b041467180b7199600a403e800119ba3aec239855908421ce42c3842b0ac22d2a0ccc10519c6042405b8ccb0156336c0118cc900a6022c0108cdf107211b466680cd03ca03b464c81650332139c2768ce10b46161c2ac8cdd00fa19ec39782c4833302ac66d808b0679042601080cf01ba03342368cde820b04146688109004633240f980ab19b613d405b8ccb011603cc0d48b2f00f6334c0b9c34d1d1d04260d480ab19b603cc0118cc903e613d405b8ccb0212022c5978a8510f504160828cd4829f02dc6658029004e01ec03e8cd3029e3372082c023199207cc0558cdb09ea022c07980df020a32640088ccd0332339c0b981ad82ce1c820b9c02700f6334c0b98f308333037c0118cc903e602ac66d84f5011617f406b4173816e332c0558cdb004633240798337069a335c3e28173106d041606f8104829f11d414c81b5085104160118cc9011607cc76540d790823d841e940b78156336c0118cc900a6022c03c81eb19aa035c06f85eb016e13dc67140b7820a335c01080d7016e008c0cc8f250156336c0a7845d19ba3f3c30d414f99aa037c0de4105820a335206bccd501ae02dc66880ab19b6008c6648021035a33540828cd701be07bc6738023199207ac03c80ab19b6022c0798021165e13d47608ce2820b035c06f80b719a2009c0fe8105029e13a466941fd8156336c0118cc9004206b62298457019a337c0768b8719321aec66640d781be07bc673802303323c9466481eb0156336c07980cb05b20b4c66b8cd3067e035c08281ad08c6115c2a38ce319be163c73884bd1c9907be66a80df0156336c2328023199207ac045807900a63c543e88e6f1c4a02dc66885fd0fb902de0d480b719ce01e40118cc903d6022c029819903de02246e980ab19b603cc17b80ad165e1f140868cdf09ce13b467184c119c211b42d18586816f01e40118cc903d6022c029819903de02246e980ab19b603cc05b41ef8156336c011802108a611942318ce719c60b5c06682f7021a130425e8e7e837b008c66481eb00f2022c07983b31cba059c2ae41a981be33520a7c023199201e40f5808b00a63c2a082c023199201e40f5808b00a60da205bc7c519c611ec0a940ab80463324029808b01e602ac229847708e211ac23c8ce319ba337c67381f300fa037478a8b2f0ac213ac67083e719b233943338c7a8157008c0558dd30e6a02dc64c8cd501ee05b41f3883119b103de06f8edc816f02ac3ad856100220fb41f483ef199a337c66c8ce10b3218b405b8cd48157008c664802916e62dbc0d48cd7020a02ac05d81f303ca07ac6718ccd19960044084810b193203dc668814f02ea06f43068b8701b7036c673414f8046332407984e709f605b40a741bd99aa022c0148b7316de05d42f5860d04be339c3c1866b0ac2103207bc0ab05aa03da082c023199203cc0a5810507c106a60118cc9011603cc01481f117e6052c27381750bd6041464c816d02ca0fac6668cdf031a03740d4826b19a106a62aa871e820b00441f7862b199903de01080cd00463324079802916e62dbc0f981e503d6338c6668ccb002208340848c990c1205d427384fb02da38bc76e40d786c61d92011c08b01e600a40818ccb00f2008c0d480d719ce0b6416982d719aa335c6698cd101be0cfc02a80f7020a336c3988ce307e233745fb845f0fad041601180d719ce0b5c66882d319a6121c01180d719ce0b5c66880550206332c16c8cd705a6334c19f8cd501be06a40658079011603cc014877b18ea38a43b68c6881ef008c06b8ce705ae33441698cd30442335406f82d919ae032c0818ccb020e04140458b7316de17ac3068cdb0ede03dc12d40d799aa035c66881bd193201440818ccb0046037c0d48079011609a43298e6f14d2037c12e8ce4837b008c06b8cd105aa00441ba40d78352008c0818ccb00f2022c06b8ce308ce197406f880719a60b446158cd681af035c22d82e108ca194c66f8ce119b617ac1f283ed19b2326467286691062157c39b40d780aa037c0d48103199601e40458e6f14d206f466b80d7193200446668c5d03b319a467240d78352040c66580790116008c065802901ae336c2fe8c2a81af14140ba85eb01ad06f606f829519c906a601180cb0186040c665808b004202ac05d81ef03c607b46718ccd19ae1f5400882d519ce326466880db1efe336a06dc1ff19c9008e010802319a2036c06681fd19ce06f466e833b199a03bc66a81d9035233920ecc02101b6033419d8ccd170e07f46738cd50cd6116c067860b19ae008c6688103199601e40ec8650867706f466e81fd19ce184c0818ccb03c607640de8cdd0042036c06680cf0046334402a8079011603cc014802701121d8c403856319a507660fe8ce70046197466841bd82b6076466d81fd19ce1184202802101b60334067802319a2040c6658107011600a40ba85eb037a305467141d983fa339c0118cd10bfa07620fec02101b60334067860b19ae008c6688107020a022c0148b7316de3c4432f85eb0c1a199466d81d919ba108c215849b19be115c242879b04bd076601080db019a033c0118cd10206) (ReplayFast.packedGroup 6 0x338c60d820280af336c0078cdf19ca19a402b83f30191015e0078cdf04e219346684013801e337c66d80550b22004a02ac0ed19ca01642f885ed19a2339c16b8e728027336c0098cc9001e337c076805900ae015403d807d1106334c66e8469019a3d0c169861880af03b402c802108a611940668ce705ae0b4c6688cd300ea0fcc5be815d19b21e0c27387d1188501560088ccd00aa335c0f382bf00ae03b406f8ce500b206943c9825d19ce11bc06682d71ec6334202ac05701da037c6728011199a01643e387c919ce19a41608465016a1e543c9840b0cf607a40f18ce3199636e42368c290a8e03e466e872519a5004e0088375002233340f2800f19be03b406f8ce500b21f1c0098cd1089617c432683d10e3d004e02c80ed0f8e004466682d5004a0334671846f0596339a007c011199a003c6688055199207940b3806d0026336a036cce50cda037c0088ccd00da08143b88775173e29a47b58c5d05ce334c66b829b04562da41e58cca80db004466685991dc1004e0078cd10022333402a8cc902ce07941388ccf01be339402c8fd30026339c66b806d0b2e338c03987d480db115c10287771d7901560088ccd001e3344672866d02c201d4763831b19ae0afc62e80dd0f3a336c2b084571d79003e672866d0022333401082bd001e33240b0805519b602d43ce85611d7a1ccc671850500da057205ac0df05c9015615e84570be23af40cc87e4801f0af406f8ce5002233340f2800f19b6115c3ab400f83523b840078011199a079415e805519ca19b406f80591966338c03980b508b611546738cdd0faa122c66b8f6f0fcd02d615e8055184d003e0088ccd03ca0af402a80df19ca01f405a800f19ba0e5423883ef19c205a475e87e5029a31d427387b704b506a60088ccd03ca33942c885970b32338c67081a900fa01e405a8cdd199611cc2ac858709ce13ec60b8cda83530044666859919c2079415e805519ca19b406f83ef05ca336c3c3879282eb037c10240dd999a037423f802102ba13fc2828ce119c616c40be845910ca218c60341618022333401085970b321524671410999aa19b406f847908e2339c66e8109044608ac667821f19a504262388cdd00fa11dc671847919ce037c010814f021232640088ccd05963db4664414f83e607d475a410980a201f4160845318e63b4c5c5802f071a373a082c10519c211dc02e805119aa04240ba8505199205b407b8bd9029e03340a9c08b19c9053e06e82d5059e0b5c66b8cd319ce07c403d82cc82130e3466c8037072a33743a0866d19c904161f384fb19b23d9c01b8cdd19ca3354336874081eb0cdc41b406399aa05e476380df00423dcc66b831b063a0c5466488150e5e0db471c80630295022e04587350ab605fc3a8408b819e022a079c0cf00cd031e276831b199102f615e8bd918ea02c205bc47f01be0f62057ccc903e23f5a055ccd31726332a045c17f1db902260b08c988047326405780bb017a008c02e87ac8047333466a89f5199a32640448cd108a6008c066849f011630a466e845d19b6184425087c08117114c2c684e702ca02bc01080f50de6374c18a831d0e6a2052044c0af017602f4765402385ae1aec6684021805202ac66d80b719960084229846308ba115c6718cdd19be1564210849518510086063810519c6054c673814f021200840118cc9011603cc0448ccd03ca06b2044c0ab19b602246688cd500223264623819f8be233920a9c153018f00840448cd10156336c0118cc90116031c0d4819f19ce17f46018cd705a2335466982db16fa337c3c187d1172e1ff466e8db719b1067e01080231992022c07982d905a6335c66981f10e29031e010810519c602dc66580231992022c079855919ba01f40d480c719ce0b6466b81f1165d031e0d480b719960414671855919ba151c010808919a202ac66d80231992022c2fe8c031742335c31882d119a500860d480ab19b6008c66484ed19c2139c0448cd1020a338c045802103ca333400881ef19323dfc67340218156336c0118cc909da3384273810519c6022c07980c70042339c0a781ef07520eca010c0c7011233440558cdb00463324029808b0bfa00846348199988231d43ee4021820a338c05b8ccb004201f466e84730ab239fc06640c7820a338c05b8ccb0196031c03e8cdd0ab2163a063c08919a2008c6648053011631a463a80c719ce0b4c2d340c78156336c04585fd04bd02260828ce301120b3c66982d719ce01ec0458cd501be008c664805305aa335c0f88f15018e067c06580f3033233340d684e70b1d067e05b8ccb0156336c2a385590e4a33720ccc089059e334c03d808b19aa037c0118cc900a60b5466b81f11e2a031c16b8ce70196041467180b7199602ac66d819909ce13b467085a5037a161c66e85470e4906660088c990112335406f802319920b5466b81f1059e334c03d82d719ce030c0828ce3016e332c0558cdb011603cc390815f02da067c7e881b11b76337a044c10519c602dc665810b0046332404580f300420424044815319ce053c23d80cd165e07940f88ccd19ae0eec10b858c82a707f40cc414982d63b72044c1990156336c04480ad19cd02260118cc9036a05240828ce3021202ac66d8053011603cc0a7847b0112374c0a941b58332041467181090046332404580f3036a)) (q (ReplayFast.packedGroup 6 0x1cbc71c8bf309ce0f9c66d87c519c616940de402f801e326407980028027335400b8079199600340028cc903e2000c0078c99004200bc5c38ccd02ca052c7498759038205c4009402f800a33240078c99005e38e40b5814a805f003c64c872f00cd005e0028cc903e2003c64c8e5d19a900461118b80800f001412b8322800b00140038cdb0a0a338c27f8ce1001e326466a801119a202f43b887e5002e337c22c85930985005e002800719b6141467184ff19c233540078c99000603bc666817b03d216540ba400799aa004466882bd000a139c003872f1182391c0cf825b002e0f3a003c00f193233540088cd1000a139c00180cf000e338c27e8380800f0af40078c990006118c01781e9199a2e1c31480b1000e20343c1402f8006033c01a401199aa00142738003019e003c64c805100421b5418d831919ae0afc0178cdb00221cbc40a875502f2338c6668463029e2e1c14480010c5100460178cdb001e326466a802100220c6c66b82bf000a139c00180cf00a22304672808b19c23aa46718463029e3122017c00f1932001400184ff02a63382008c159000b000c06780c1001e32640108b7316de05740af8071000a336c66a801119a20c6c190831919ae0afc40a872f0e6a1cdc6ec80b30ab629a419a82e5005e333c1118b8119b220b43128ce4805f057c00180c5001e32642448ec7199a084c2c64011800a336c0cf8cd5057a003c64c800519b600840ae80710006033c19c40058042000c007800500ae03c41f5800580420574001800f000a2e1c0cb4005801e11fc010815d000608440784003801e32640108cd50022336c0178cdf015a000c23b847919c6339c0f481f3199a3324002805500ae33842c981e080ab02b40088cdb000611dc67181f3015e3322002c0ad0022336c001847719c607cc664800f193200840af817f02ba13fc6704003815a00bc66f801119b6017c0018cd119aa003c64c8005199207c40f98cd719c603e43ea8cd319ce19ac100400580aa00bc66f805b0022336c02f8cd50006334415e800f193200840ae815f016a1cbc723848704b2097c66980050bd63d9c3dd80cd19ba3364169806d19cd02d60078c9901ee335202ac05519ae02b402d801119b6017c0078c99015e33240f98ce30faa036a057c02f19be016c0088cdb0006334466a800f193213fc2828ce119c6164c05e87e509850156056801119b607c40fa8054815b02bc669805b0022336c02f8cd50006334415e800f1932037c02880ad18d201f466e8471019a0b4c67380b50bd6155205ac00319a2197444140af80b633540018cd1057a003c64c80df00a201ec63480ad801e326466a8003017a3342033c0370c5100be02d801119b6017c66a800319a20af40078c9901be01442358067019a0b4c669807b015a31a45ec802e815b019c0088cdb00be11ac06682d919ae0b4c669800319a207d40f681e719c6332c66684871c2210fa044c1e51999019e6738cd5000633440078c9901be02f4672879704b9016e0088cdb00be33540018cd1057a003c64c80df08a6016c03380af02da335c07c8cd30112337c0568ce707ca336401b8ebb0e5e339472385ef16f902260448ce319aa000c66882bd01be003c64c805b00ce02bc66b801119b6017c22d87d519cd02b60448ce319aa000c66882bd01be003c64c805b00ce02bc66b801119b6017c3ea408999aa000c66882bd01be003c64c805b00ce02bc66b801119b6017c22c846708be337c6738cdd05b22f02033c01119b6019c67184591dcd019e0088cdb09f63b9c0078c990176004466d8cd50006334422a8cdd016e3d9a02dc01119b6017c0078c9919aa000c668802100e205742828ce308b2119c22f8cdf19ce33745e082d319a6121c723872f005f20c410d40118042016c05d802f0022139c038815c80b7000c668819f19aa0af40078c9901be0ce202bc18b02b90046017805b00ae11740088cdc80af33540018cd1057a037c01ac19f01ad00460088cdf178233540018cd1057a003c64c80df1efe339c67282d30be2334c5be87831c8e1f4439783cf000e20ba017ccd5000633440078088802333540018cd1057a003c64c80df08ae067c19c400380060b5c6738cd500ae337c335845b059e334c03d82d519ae0ae402e80df001e326401a8ccf044602b466d801119c609bc0824011801e3264028802103ea0d9433d802f0fc20042032c10519c5015e0018cd505ae339c0ec82b905ae339c1678cd300ca037c02b80670f263daa033c62f0c9d015e16b8ce7059e334c0078c9901be119466d83e500ad01960078c9901be18c466e843919b200dc033873714d207647b54035806a0a743c2405799b220c439b8a691ed5000e001805719b5000e0018cdf00ba019202bc00319be01746728cd501be003c64c80cd08de339c17c8b4c8007017466a80df001e32640288ce50cda0334229810919b63f4c673847b08ea338c66e814f00fa000c664831b1e6e335a001c4f503123d04001805680db11fc2188741070618a4325872f0c3e104202bc7d10e7218a202ace9d19910046016838d072a336463d8cdc801f33540078cdf07da0042009c0f5036d00460078cdf01da037c0088ccd00b2008466d80550026015c673846f019a0b5c16982d919a2334c66b807b04422df40f38bfb0efe1174231854d19ba) (ReplayFast.packedGroup 6 0xc4a036ce491e510196036806486cb09741a743538dda0d4a1b1cda51ea10d4e358834b898212fc01640f3979e03cc67884331a910d260808c3e867f1704325854e867b28940ab8a5686771bac538433995b22c6c576851515950cde28b8ee486430d2c21e4311885a18ca17cc4b90a150b96045888f023222da170c45b18e50b6e731899e85af2ce45a0862116590b56567852316390b4e358830f02022e02115c22b0e763d02168c3a51b962f2a167c6a30d5a185a0a9c4ad033a054a166c26304ed00d629d8034859714ec5a942298d6a08a2164c4810ce50b162908bbc858705645e142bb92f214844b742b98aa63f244b78113142104360ad810c8547140415142ab8482092c01642a38daa388c7ad42a189622d5a08ac2a11f5604540898a0e8543239c448811911710a76312814e852b0cbc48542898a4a0d4a137c9f706aa0d744ad426986ba0d644f7426192a609844a241b7836e0f8a130c95306b227c212ec11f025e00b20aac155185d08260778208817b0bdc05e425b88363f0212cc0d51ee908c63628cec845b18ec33b41f38aca379a0f6c02703e5021e0f680868457117420741ad8a7606b2111cddb04c108862b28580843f14b47c7421b8a562982109c6d71c61083631f82b6840b159c42f40c783a6031a101c4b11f19080634e86a50cb2186c23c8f791d01066e077819a80b3016479a41ff8d6e13820fec2f71e0507d637382a283e7006c78441f18dce36a20f7c01b0f21079e17a8e368153039c05441e5809637d2026c13b027e01345a841e38d4231120f0c135024630b20ecc56f0c82125475041c5874a14847ce41698ae604ac29d8a4c817330640b480b8837b1b1431188568373019c53141b588061eec20041ad825e0efc1a741ab84da08d20d4c6b7118d06961d68346833f11ec32f4199849a3ac20c6c6b71e65062e1ef86d10962141a0c4c6bd0e0d05fe1af84e282f7085c2dc4175874a129c08a8bd682e7190c6f1417196722d043258b3e82db1b44286416988de31c443e80ef0f150596555852511e905862b8834681e303c46748cea82af0ba41aa830882a710243fc863282a30db41798926829f16f4362866f106620d440586e10c0505364d181ab135d052e11e880b0f3e38fc2eb414988f63c42084c08f0b9a1f0c00e813a820b37e45f0815b171d040e1af8359135d03de35b8b4481eb32f42178cba81e72f3c6a240f180fe33a469b82a91a7903a607380a281c31c4c5f740df84fe39f206ec4e30d16175206dc1011949036613383711de1035e1eb86d509621afc1df83e90a0208740ab8c3d045a00b2064c3590fc501160228dd0818f039c022809e818b148442b40c1890219ba05ec36d18da040c19340bb9e5a38744378bdb1d1902e6388863f0cfd02de1bf86ad062102d61e18c1e8167170c75140b19eca2012057c3df015502b63438683118d02ae1358618813b0cbc47f408f8052007c09d408b8116045408b894c811725ac0898a0c811327944e98481136d01b6612806d0a4a149c54f407b9f5a2aca038c4730199000e0018cff19ee0a7467d406d984a2b6c61285231551019e37e837680cb019448488e70a2a23ca032c06511d62372032c52111b5018e6eb858c80bf24841978a3480bb2de45bd8c7e80b701dc15d82a11ca9004602e801080af0ba41ae823d069209fc62781c5061101561af82aa806b0edc7bd402f8c860daa011c71111f1008628b8c04802f0d5c4f840138dfe1bf4223844f01d20272007c0fd037100363228ef2800f1ab434f8324800b01641fa8ef48007000c6bc82a51ad1000e15482a11acd00060068cd1000a33240078c99000e33340b280010006033c0108cd505760afc6698cd704563b74009872f0f12332a009c34d17262da40df856b011d0036003800100420b241618cd719a60034665834d17261d340df400d800a3324001800f1932001c6668165019e0382003c00119aa0afc66b82c119ce0af466880b9000a33240078c99000e336c006872f02a2139c06384f519c207bc671400d8006003c64c80051992033c0a4400780020afc66b82c119ce0af466880b9000a332400180cf018a003c64c802116e62dbc3088315063a3abc0b584e7102a0544397400180020034668801308b2338c23f800719b602ec0028cc90006033c0078c9901e2063471984fb02d9004e0028cc90006003c64c8b87199a1aec66a400d800e336c001800f193209ac0068ccd170e1164032400d801e018c64c4007800a3324001800f08ae11942318cdf170e339c0118ce280030014664800f193205ac0028cc9000e02240018b87000e02d439b8a69000a33240f58ccb000233540078c99004200346698f9119c900361058b92800f00040038cd1001a00146648003019e003c64c80511cb5003603d807919a605cc6654007801e32640028cc902d600040028cc90006033c0078c9900a22db45b88cd5016a1cbc39a8737000e15345348ccd05be079406c867b06be01e429940079c8e38e40028cc9000600841058487088202aa000c0051992335c0f88003019e03040078c990042001c668801700f601f40068cd319ba08ac0098cd91e92333c0008b87199a05941184001804201ec669822b00fa337400180c11e92333c03c8ccb001a00040028cc903e2033c0078c9908fe03c4118816d005e))) (q (q (ReplayFast.packedGroup 6 0xf161c48427078a11aa0e4cbd5007a028c05283fd1d6e007e00f81c8892722344678085114110265ea803d080510062008aa30a3e2382200c5250a2e23b21e3c35d023206a21d3c7c31ded0e4629d8b430a922d420e3c35f038d0826480852111bd07fe1d6845c802b13d46da801481433da4191401589ea1c442a580a10bda0dc41078fb110fa07dc10b80cd092619fc33c8705029211d42d78287080e144c00a854b1e9e188c4c08ac5122e299c3b48b00837328bc076c32f122d028627a87110a961b5c0dc80ed0bda0dc470080b901421b0405888051bee0bac43e8243102e07dc104867f0e0a18f4331847908f611d46eb8407026e04841c8806503fe2b845938af916262a2c20487f683ff084c5f4862315ce299c5628a93160207fc5994391821e152c36a806d01b612346458ad107fa144c0a380610722188c48781810eba1c5c55e8af9058a2c4a1c8cbe9122e06043ae86b309e606464ef835714cd028627a80b90bda0dc407681b90e22152c0c880a1072219fc382863d10fa198c23d84751bae3c142998be90426188c1d38623065e28ba1d3c8c5116a228c47b88d112220ba411e84c2872313d42d185ec81431b5c27a854b037203b42f6819101720dc438885450b4619fc382863d10fa198c39e847908f611d46eb8da307f2100405080bf078e0e4401f83a7197d06461b881910962198c23c847b1c1d064605c83710e22168c33f87050c7a21f4331873d08f211ec23a8dd718ee118c0df85b703b6077c0248c5681db06e427a87110bde04c42f68371017203b42cc84790a763812076c67508de082406680ed1f9609e418d8263032204bc12a45ef8372152c27a85ed06e2168c2cc8479092e01d47008fb904f20ff413d8315063a02fc00845ed98e213d20dcc4f50372168c33c45a5986211cc0db41b9837213d22ccc7111bfe033200ac0150b4a16620dbc4b30ace06dc07e83e28b6f3a9401f83fc8b4f3bb41978e788b4b085c21f86788b470dc424845998e1e0f82250c6bf087211b2248c49109420332288caa115610c6635783190a21153e175815d01f60c3a09cc1390a9d165e2b884b5087209741e183668b270244066458d9f16107a2a5c4f50b1a09ac05785930cae152c066458d8b1a13d22cac595115a147c50245958a2e1494457416582ca145c28f88e88b2719541ee86188b1b02e47be8c9d008209ac3698d5700ea14042c682548b1f163c56e852711e9163e28d8ec28a0f12cc283458d804e0bd4789458782b214d403a80d91bfa013c06683db10561104702458584c609e22c0c3ad005905ee21e817b019913d627a86230c4e2cdc6ab826b09ea189c7c386d30a02017a2b1c2f306da3214636455f8ae61abc22d83bf10e91576511832f120d15562978075042a013a2a8c57f19010e5e1cb83fe8a9f0494016418d894e06322a6c2150a82153421e88d31c0a16dc3ff83d50f7515361b88fc68a9701cc64e4549875a09722a3c2f71e4d04ae03a812b0a763e92299cd431455141e35f86ed1c2a1ec2282c12306d113ee3738b26893f303424f44f589ea1b4c1358d5709f614061758df718f213ba27dca2b065e3e1c48744f589ea2caa0fec1fd1e2513de1358e9489eb189459144ef88ae2012276c705068d13ae10b837c89d303f409e42a18a520a8217cc57f05f113862b785b880bb021402e44c384fe16fc1ab86b5176a10244128e1f0c71130620484ad033a1ed42a844bf8742043c52743eb87420faa219c23d02ad05ae22582b082c720242be863481eb05ac0b18ca681e703cc0b580f5182610b42198ca28953330c0b58d4e86d330041b4435398020d4a1a5cc01069501b6600806c86cb30041b241e598020792169cc0105a50aae60082aa84bb300412e42a398020a8a0aacc0102a9078660081e08413300410440b9980202e206bcc0101ad01c6600807081b7300406d449f980230b224dcc011d9904166008104891b30045c0448b98023d22244cc010f1512166008f5a88e33004381446d98023c1a235cc0110dd039660080e484cb3004132446998023d1a233cc011ead02ee60080ba88cb3004736446398021612230cc011e35117e600875288bb300477a42f198020bc222dcc010a011166600848c88af30046fd445598022f6a07ccc0101f1112e600881e8883300441c443f98021f52066cc01019910f6600849e805b3004016443998023692218c287080d10a66008b6518163d1441043878c4e0e941c38340838b0e940e283878d0a1a1c5e485d48683381c63241ff8b7e102425483a5070e30140ff87f10682213a210c84b1921105608c872a8823300476a440f87620582099cc0102663be2206c0fb02b9102e421815c81eb03d465043f3995a05e469a43f182d6059c65843ef8d061a3439543ed894e06a21f5ce270bb50fa62b38afc87cf0e845a843e58136191415b43e18ada21621ecc64b0cdd0f4e2de86210ba90f462598b1e802b15b400a43cf9c5a265c1af894680af202440988850bf6185402b43cd8966369a1e5c93706ba266a1b1c35706b224e2098c53b02623a145ad86af079606b47ab83ad06c50f2e1778b5a8217042c0ed43bb8c960c4433743b39d1e0ac21d4cb0f04fe295203ec07700fa33d21c6c36d1d1d0e1e20487ea87071ad435b8aba870318fc3d1436b8a6e15b41b343699b4a) (ReplayFast.packedGroup 6 0x40e1b1810312b9107620e885688fb11f406644a98c4e215a217c3cb04321efa212c97b15ee29743b48aba88473bb46cd4179998605e425481831ac510762118eb30c510bb600782ec86df358c0b38d4e83d71074066405b83d6016a170c29306de0a5a03ccb51068e058421286ff1bae0df2028c0791ade35c465b8cf91aa634ec6bb842f00a207ac17040d19982365c6ac8d4b01a2348a1f9c5ab0f010fc61f883f28ca7194c56446558cd212a2274c98315d2195456340b19bee02c42748c6c8cd70cc43d487a519561e24657430d8c4e0c32334c2eb0095199e6818d7f04b2361a019c9a1136a24a44d98769113100c60198031000113ae111837688231c4c27540b58ae218bc0b0841f0762049405a84108cc709fc31c46618b5223ea32ec923163a07ec4c5465784fe26fa025ca8f061e012c6e14655894e29ac37583590351194e48e898514d61da458345518c420b462de82d0877714bc2a8422b90a20eec325822a8c0312cc300838f07c5161e36285868363106c0d8802c8ca302b442b464f8d8e146c42b40dd908a211c40580dc83d312040608cb518a219cc2cd82c103d2390a326c56718bd183e3078a050a362822223c64508b2111a31ec6e71f7918062598f0d186111ae456852111611186347872a85cb04d4091846a801b302c230800c81170b9404588e488d3124433f422b845618020e4c74503910c660658468816b1abc05a41ed8d460c620e2c5210389052e1ad814a83c713540f1407d805207b203cc07900f90e0e35983828c731b9c43040dd8d6a0372064c6eb0191016e06a805a815b1a04056404385d63d7a002c04300090b8616082e08b4b1b9c5d444f59e3e216a200c40115c9126e27a85210a36258a211c42306be0d5c4ac442393560d6449a41b7836e145c29288be836f22f428f8a3c828b06dc21181450b49115e3168c5a861b3b7c56c885685e31bb425c849a854f0bac369826b06521b040ad82a708ad04e609c8457061902d61778139016a0bc2319cd7f0f5235ca2a7c2eb0da609ac2a783288c6316ec3568b4f0bad119e17884668a031b4c1358d570a0118be35784b7096a1042316c3bf075a04e421c8f7082171c1437b86b101fe042a315c355065e225a314c62912aa0d7c4d3462986ae0d6449846278c4e256c1ab89368c4f0d641af89ac88cf119c01384108c4b14dc5a88b53096607cc0cd83ad0845062e295818a825b093c096462384a602ca19bc337154e149447844c9899224941ab893c8c3f046464f46138c22267c1af89508c230d741ad893a8c1f148428b8a128c13065c07d81948c0f0edc2284603877e012c1b3425d8872069409d802d075a0da20d2c53b083e14ec0d2825c8bff2ef464f8ad284cb0f7c13245338a66148476445fd803a09045fc43b58c7e0ed47ae45f78b821eca288cad50a21171639e8eb68b6f3d9c72745a38b4624cc1ac89a88b470d7c1ab89568b0f2b142908b16841334e4104432186420514187454d9e3226c2061c0c3043113261af8359131911e629d8b5088132f4c45d413d8e8a1022011c87d18e21c44531813d00450f2e1da82b286cb17fc303419b836e2d0a09ec19b0cfd03b61e5847906be253205bc68d0991017e07f813c802b00542d1805f01da0ef405b838b0c120d921e3c3bd078d0d9600a805f077a02dc2d180ed146902de12880b681db0cbc07683650c4a017c2d1801507160f1448b447985fa0d6c1e54365865e0d921e3c53718b60dfc25a84b70bdd0d9600a805f0b46184417e836512420f161de80750a761eac2e284b51bd90d9602f80150daa12c41de852b0436317c62d87050ae60d941e285b680bf005457d805f0c22182400a85a30c1e017e197805e8713190c63e405f80be0e2431286111589017e1c4805f06aa0d6c31285a3002a0e2c30185ff060309345e9405f8712189402f80150c22084c2c3891715ce129c28b8301078e1bf438489808717395c369826b17fa11e47bc8f9887130cbc2a685a3002a0bf42fb8643049a0e241aa83c117a60e2c464454d8b46184402f861f0bfa153447245fd8b4617f428b854d11e117f631185a30bfa3b7c2a688f10c262462311c5a30a9a244a180c4a70a2e0c045d385bb1911187e2d18acd0b46017c56c86110bfa3b7c5778b37167a184e25385c106031acc18046118b460054369826b1cae2ff423c8f79002a1b4c1358f988c1f2bec51a460391460934301460b8c8213b405d815b05f1154640c8dab0aa1017e00a85a30be2017c12880ed146a18263128a2e80bf00542f8805f0c4a03b44028a2e8c0f26641ab835f13e60bec4a446038c860e241e0838b118917fe1ad835506ba26a417d893281db03b402f45878dce2cca076c625002a161c2f880ec80bf005457d85a30b0e017a2fec6e7167917ee7d48ab50a4e23922fbc35b06aa0f2c17d89ac8be3170c27b45ef84a6091401644ed877212540ec8de107f1078e0808ea4830b06140f1437f86fe0e2435584ec816f0dfc05b85c50b8e04e2261c45909860ff21c5c643048e3e541c5869f017917b636289de89471fd425145b79cca14ac2b38eac8b4700542cccb490b4631c21c5c45508d60e2a2a5c5351f69152651e851b147d14ce55c851b155513d64b8896489873d9c22443c581f604ec02583c4876b011c15a4365876a0e2c35585c706c9)) (q (ReplayFast.packedGroup 6 0x19240288b0d153a2cb460e8ace80a3002c638887d0026086409b8497100a0944124836d17d21c341c1805104a209242d685e30c622be44ed8a5f151618dc5934051909613945f68190802701cc64e85c48017004c005836d0f1a0bb2005c70d100a0944005854f03ea1c340098137001601942a2854f02422014127824900a20dc4277805d07320e4c03c869f07f22d1c0c1405d900a043c0098121026e002c2a7870d0a8a0194028824904861c9c1b8825109de01e4043880504a20924009854f0e1a04dc2a28371024213bc03c864702ba018c032830b021e093c12182370d820bf402e856b06a61dac18e816680f30eac22c83f91ece0f542c9844880bb084c36e88450e2e202c23185ff08c22af2028c12104920bf46c8805118b23c3a028cd7f004a1e5c3dc84dd1aba0744333402598ea1a5424383311ae609c40bc400b8026048438688050616093c12186c10daa01441b8805d00f202d400a84ef01b6041400583d70ef2070c01283f8816b01e44028243049e004c090805106e2017412487270daa1c34128813707060c2c08782370d82018c05a86ab0b9a0f5c3bc81050aee0fe423f8459004a03444de82d517d217ec03d82090ce6053c2d6864b09ca0d5c53540d18cb209241288be9070603444f4855102e20492068c659049209445f48383046e03440798b2716262c8c4ed864b024b0a7c3b040f3849208dc3188f530b5a10840c840d1967a2cac5668b77153502d640280510486093c009812106e20174031830b01a101e64028243049e004c090805106e20174386825103ea01e2005c171001501e628988050486093c009812100a20dc402e824906c21b5409b870d0616043c128823700c602d4194827101a217341eb866d00f10346360806c816b144c1b086c109fa13fc27c839d0cb23bec0df80790e5a116423e4079870601e4043c2d102e227a42d5862680f301e434486c513be299c1a18b3280f32fa436e8857108a212c40587290c62118c337867f0cf5018e32c803880bb0f7c27b826b0c3217246e7865e80a31b540098121100a0c2c192827106ee1bd40e188050daa0c2c19283770dea004c1ba81d5102e09245cd81f704d63164138832704a2090c360851309fa13fc27c8b550b9a1de41fe847f089e1c344028251002604dc0e0824903ea196402881711b2a35846c18d09010e363a028c0511c361b144ef8b0116662c8c0c884371589014636e8845109a202c2f986310b3e2c4a009c70d100a0c2c0878251049208dc36080130162012c09c854f0a8a019402887050dfe1be403183290d86196403c85690b1207d402e407983ea2fa420e82d102e227a42d584e880c709c41be8dd707e606d2028c8050492004c058830b0096010c07e810102721c3403285450a9e094411b86750b1207d402883290d86196402ec4a3044501462c4880504e21954211401380260db4402824904860a4a009c013016a004c41e81250272153c402824f04a2092412180a503061a8434e805d00c61c9c190831f063a0e5426d865903ea159c2c486ff0e0a20f4402825104921b0417e807906fa1c641f980cf00e603cc77680d100a21ea43358d7b1a7e348c6aa43958b020d1a031c12509de0eb4069834680bb04e4009880504a220f42a781f50272049400988050492093c05281830d861a74350883d0a9e043c12882370d82018c190805d0ace19642548589044715e40b88d9c80bb19d402e4063907a018a0c1c8050616060c0ae832904e2088c0e1c2430d8213bc24683968027049409c854f100a0944124851309b214e40e180130d86135c0fa839489af096c27743958b120e542bc83f18cb20fc21caca53046e1072009c139100a0c2c127824903060dc40ae832904e213bc00983950cd9070e29c84d309ae136428981250272153c0878805049e094412486c1014a070c34e86c300c60c8433a81f500bb08dc02e86470ed512a652984a90b471b74422880b10ae18a438585a280bb0174251ca530839018e361823706ea196432e806303ea294c20e863287e305c46d041c3900a092412780a50272153c18582510d82060c190815d0cea0ca4138822307e207d40e143f19bae0dcc75784a307f9070e2c483f11dda34146628d650386357a0c1c37503060c9a09cc8050616094412486c10daa04e4021804b06520c9c138826b0d022e6c11183a68d03010c360837d0dea0e9a2a8c551163519f6292890a889f0ddc22786f50cf9113e2ba806706ea074c22746278c4e2a5233fc64b164519ee52d835713ad19be3378a8b09022c4a2a8cab715022c442a88b148cef0fd413c46759d0e104a009c01308b239ec224465d902e018c618429386ea2154061829285db0bb41ba42d585aa248a168ca9916522cd41688aca88c31c2c2eb8461158901764f4898b0cba2a741af805c8b170e945654463966e2d7c5954139900a093c12180db024a04e41d6852b08c60f5c5a886ff06fa375c2c58be08ce70824385807a88c7049409c83ad1cc907ae0f584628cdb0eac22c83fc8cd31bac52f463382e236842bccb1d161a15e4578429f9b120a7c6c04627958e2cc42a88b2482cf353c31981671ac507d600a82d681e71124079862702e22a544db8a8903ea2a62313c51f0a4e29da2d5c1f516590d8e325891c861f1aa41878a8f0dea092473d822318e1) (ReplayFast.packedGroup 6 0x3f120c4c713054a190c17782b3056e20a414281890152034c01785c7190d0a9600480150e96066e13a813d095e0a920a2c19b16862d441c7814485fb15b463683cd1872163467942938966159c14942ef8e2636ba176c4b30ae60f8c0388c3085d728c41aa8a6a85bb1bbc179836d05ba028434f8bea81430bcc1b68b67095e0282152c13f1afe35ac6818d29054a226a172c7130ada16d42dc85291cfd096e12d83e883570bd40d542e19d1e3e541238c87000d0b66258852d0daa056475642d786e20db411942d386da321a168cbe90d6607dc14f88570d8a386c58b8b83166d0a9e2f68856853f1844264429389ea19d20dccbed0371013e103804e81530adc054837c85170f041d78464850315cc01782e516c5005e00b899484d309a44a1427f92823cac4f6425b811e0512128c2490a4a093e127835d06b624aa127c99106be2502110c221127d0926124835d06b6221a124c89506be2222121c92f06b62512113c35f06ba2652111c3bd0a6e0dfa110c35f06ba263a0bfc6f102fe0d744cf409d90ae1ba404e8a1c841311bc23d8a44816f02dc27941eb8a4219f20eac5251239070e30683fe833f1de40ba419188b211420c7c2ad1736013a09bc1370501060e31d87a282c7058c5df4179889210640664175844e203a0b3c5271e2d054e29288c2829f0e945d54139895a2f4209bc1370a4e146c44e4137913e147c4e14133874a29e2096c34b0836155c77481d10fa62f1a029c1a907da1a4c0294129877a0dfa092c58b1531048628784e50bd216b42ec868f0b7a13345614087810e2c9208ec6a11ee1040e1df83e881b700b406d80fb0a15040636e88450e2e202c7598b5f15c62a346028abe814302841a840f3858221b2071c6eb0d1a28ec05a8a4281a3152428b8521148d02fe5de84cf074a29f205ac3a5192e2f2a058c8d911d207144854089866e2a92043ca5d04fe276203cc36f02de05f469a405f958e195c520405d89ca03dc5d385ad17c9016e56686e51591014e5248a731391014634684cb11d1012e1f7865080871ad46a3400b8c422772004c00b0e96002c03a8009051600965b384af04f1008e4f0835f1305004e4f2835f130d0026005807515f620146fb82eb0e1a047400486ed004a1404009804305ad004e005812910f204b440282431bee04740048051004614043868025020604c4376810f046e0bac57d807500862fa40b880130672012a028c25b0059012e00982d08013008c0058df7023a1c34175880500ea162401285790012012c021c87d008631c2025c00b0e1a009457d812d0096119c6ab82d680971c3401180250af2162428083f0804b008c0058df7023a201411b887905d604a457d813100ea140400a802510fa31c4187804384f2063c18e81c2804b084c5f4830d0a66168a011c00b1bee047440282eb10f201d436a8535009e2b045cd837309d6070a009c38309ca16b4278857d175a004c0448a5d1642037c5924013992a373461a8b5f074a2afa005c00b0e261044009820f092e21f4638849d0f460e045a4853f03ee19e4382864905b2201411b824300460c840128043087e2e2452285131bee043c08084130096014448d88d711ce2ddc486405180a210942df805316ee28e402d896080a725b45578a4114ea054c554405193c2260c5928ae9158e05d454a404b802a194c7a78bbf101220442be85e90c6a17fc4e0827f14850096005805f1009004e6fb800b0e361c34009830b04a209241218237021e002c20887130d820bf473d802305c201e40218383009604041bb8371019a10f4028856f044200942708a4503ee067c038858308ee00e405584490f860b4c18e805302e20ccc3d28e47010e01740b78efd1a81021e6ba84871b01014e0b28052804b01e4021800b08221c4c009837706e203340808051044215bc215843d0e1a09441218023049239ec11b810f0a2614bc2a780530206021c22483a10049021e2298371087a2fa4389859105fa11cc2da81f706661ebc2b0808702e20e0c16b84e5175a1ca424180e30ce1021e565891f130e2c243b48a6c80a72fa400a82130839014603c804300161c4c009837706e210f420880cd02021c3412883830486008c1248237021e02fc04381f307f20f6c23b83dd0b6207dc028816500a5021e005801304a20924323871306ee14bc2a7865906fa00e43304023804602c203cc00b0026017e121802280a327a4028805d9122232c06488fc80b71da453e4053802a084c52985a3124229bc4c48b0b0ed22b32028caf1153a2cb456781751315009652980f7159d008e2b6862d0c5e2712009c00b0d822a3c35786a90d461ab417784570e36017c037827a801737dc402824904860bf4386800b0cca21f46388b9b06da0dc4393881700260864090813703aa008c2a2806502ba009400a8491019a19e4229847508f6101c2bc8d7d1a9a356c6808d8500a6016a012c6671afe00943cb4023801621f463880130432075401186f7026e0dc424b870d100a043c1288243046e1b54028801500ba144c59f8a9d159e2ddc5964051900a002c638887d002608640ea80230dee1b541b8824300a2144c02ec12106161b040998491091a0f5c1fc4051900a0c2c386800b092e31c443e8013043204dc0ea86c100461bdc153825106e2093c1218237026612440f5806d0cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c1ae85bd039201d4139825702d2011636280c10a26011407c41c992f20d744ea823d010a010c5bf86e917aa2d4457a419b81e6000c06080090d66062429388bb1242245c449848106ba066c373891c83370d8c5d64189852a289a022c6b309c61b7c278857b175608c45af83a107920bfc1fd8bd1094a0d3c1a380450e0a0ada0bfcdc704f609d40338829071a0ac2079c0b9000603040798a830a4e2f4c46c40f380060304079851302fe149c5e988a9112608f4042813d19ed05fe1978bd3121503ce0048a270a4e1022060c015018203cc1ae895f130a0cbc18188931d660db43c782f3124e084a079c0c1001225441ac89fb01e605961b6806681e70024060895106be371c4cf40c1802a03e400181650182398407986e7152d03ce54186b309ca215c32785ad0d0a29ec2ea852d07ce0b62060c0f30536000c0b280b917a603020b4c6e7163103063598295065e2484449886910ce05a40fb81f906ea03041b6819a82d708f45d240f382d60592060c80110660b24060859b01e505ae5d2823d065e2f4c45441698d662e0c65a8683100505960048c6310ae1b140a7cf7d145d052613982b705620ecc033834d18d9037613580dc8217289c50881c5140503e65e980f9005e350c07c8015000602c619780b081f300240178a2b001203e400180150312052436c810a829300245088387140503e6004802f145636d47be80090006005407c81b90b0e042e23582890a4e05a207cc6b3108a078c13f40038006038e10a80750a8206547e3831b01bb01d413b403390ae2e94345830701c5000e0018015100a1c4c017803306ee10441be8f7d06da0dc407c848f01ba028c19780a303561c4c07683e10c4a15dc47a892111b2245c48e88ff095a0cfa051ca2b1176084c3598be91462028c13782690a3e3cbc7df884510961ca414240a390ae147c50c40218d66028c2ca826918de211438b827f0042076a06ec48f0e260ddc297858307b616bc2848705063636ca019c02f002a201435980dd021600cc19782491152224c46c890f047a02145bf84e30f421b7c05bc23d1812010c1d0869110760daa019c033002a201435980b7049205fc797884702d502de40280dd021600cc00a88bb133e286405b86c70a3e215c29b8b9081bb00cc001802f002a201406e832f049203b615c88e902ca012a06ec59501460a2c07640a38b2a31bc51580dd14220e945014033805e201406d813f006622cc515832f0926000420880a28067201406d8003029203b4127825104920e1c0194149900a036c09f80150d6605241978f7d122e0ae447488a911b208f45ce814e8293005450888bb14060e94292803c80670cbc11040039efa000c00eced91eaa1e8c0a480668007201409f82ad1b6a3df400e8015093a3b643d181c904f61c140338db11e2221f40a4800308ea08240fb8287113626ec2038d2507ea3484693842d006500767ae820d10fa31c410b836d013e007464342ad9efa0a9e76c87a30a5e1c1403382091e210a8e7a58eeb02b9036e29b856d0e261b541508203138e0eb409d802701f6036c151858302f50a9603387a282ff264c1af894282d705fc4a840f981f205aa145c24f079e0e1c11042859046076c5ef8a2e850304fc42b82b91761005e4d2801684c3159c300425b896a103a119c3590981035e06b821e831b14640c64005875a0012116cbe70c3a2cca0f1c6b3108a076c0e2826113fa0e9406e4189831227fa0edc93f1e5627aa0eac3a106d106ae1ae83551115068e4c28f2b14d5066e4498f2b119905a650481691161062651181c5141905a6292834082172f543a280e91f36028c1f482e4816f25440428a0281671d14051873d0cf1027636a815b097a3ab2024c6e715d500f6359803d108a1b743418e90807b1c5c05b402f801200bc01e85c31d3602cc60786d31f2a0bec024892d03560ebc35e845b02161152024c7050dfa1bdc1d786d30b861af41bc846d08b6078c0858049037e1154178840b04da0cb201ec02f007a0ef4140802f007a05a400480150252144c04e40a989660fa440b8674807b00bc01e8643071205cc12382d705160b8201ec0a906da24b45e9802f0012005436b827b0e3600f400189bd013902a601782fb04f6034c033806f084e02ec791807d01f638640ed409d85f62fa4359807b837215346df402f9efa06241b68009002a00bc1de807b04b604a41c485130a560a7c109809c80f7066c017405b9462267c06f89fa805f00bc0048015045a19640548bd3027e01ec02d85fa815306241b68be90012005435981a3037221140ea80a883470624116802f001200540d181d58c860b5c15941a386da2fa414f82d110ae0b0c109418983120a14094419b8a7604a20c4c02f0dae06240cd8bd30be201920cdc189005e002400a8bd3027e01ec11685fb0cb2016e02d8d6d1a5e05dc183846a80b7016c32581d483132f4c0048015050a09ec0338dbd033505be6498a3081530a7c279402f8312144c09481a306da1c4c0b786430566321c2e380a9005d05be00481890a26068c3a5813f06da00544968275027a000c18d889b1a1605bc45442238b82198a0c4c2230d7a06242a082a50c860bbc15982a706e208ca153c71306f63a042d4821718450a9600481a306da24b414f8be91efa005413d82ad00060a9a142c27b00ce) (ReplayFast.packedGroup 6 0x6441fb8fa28053004401980150b9e02c435f857300521bdc37e806706fa0db403186d5096214ac4e38347039a09847568317033d018e11b821303ee15cc125824101260eb407280a90a26169c759859d163100a60198015002202c41258241005214ac0724029802a02e400880330162024c1258241087208dc109802906ea0db407285131d6608d2014c02902ba15cc35f820b00c60c8c13380cd08a601e2049c57304960904155845d0246034203cc01500520574191827100f20eb47c240798416031c0e682ed0b4e16246c58d931a0a33146a88503057e1cfa019c011048200cc3228079027e027c049837506fa0db41b886ff0186029c06640c384962fc40dd80c30556116c069c4bd0219030e20b83ab088d024e322824b0482039c1bb80d30dea1bec061809301de1144226838f0916056c24240c39bae030c36a85a10ff60c9c242832307ae07b2073c24106da029c10c409f802202e4137407980661fa401980110496090411b8079013d029e6438b74813f0dd41b680110872005410986b5045e144c0dc8eb30346211203cc5710c8a030c6eb80cd012603bc303406380c61daa019c0110496090400a85cf006602c437b86fd0e021c14033837d043203ac21c8279063a0c54358817502120e4c1b440338022005405880110172092c12080150d7e10e407386d500660dd41be80630dfe027c40485ad0af6212c0dc85130db2107c12e843b01f603fc194850d00f216ec12b83c90c0a245a04fc6bf049608dc2eb81d50b763dda019c24b013e030c36a86bf049609042e782b5014e00cc1798e2106da02f408480d3091a0da2073c24b048210e40088237002a084c073837d0dfe163c0dc8845108e202c0ea813b01fa19d4759816e81cf092c0d5809f81ce027a0d5c1ab048200cc15a41ab9bae030c00a836d18da034c7c980cd01de092c120825d036a03f4068c51303aa36b40dc403381860a62008c74b0021008600a836d01a100467c3807517a63e8c11080110daa056429a8e69009e37f41a4828080232f4c110823700ea09e47d18015043a00840198709040e3b3c04d86fb16ca0c7418a84c302360042019c213002a14cc36e88451016175c345885704d206aa010c2210042081c0198ece844307e4106822084db098c22141a581f6077a0c2c3b7034a100c136818485131b4c13585471aae0aac06e418582c206141b3428784ce09d2046c2df1ca202320eac2370482092c0ea85da850b0eb415542818a96033213fc87d04220ed2139c78f190e042a127c6dd18de1b1c6f2422b837e04b4016410b84d61b4c15140f3800608dc5d280d192963acc3638a4a809f01d429a804e81630024058810a8067002400a810b06da005406882130dba2114405803306062d7c07940d186da01d400a851301a206541aa8f6d04e608dc127410190ae2e9418383ee80a301c42738051020101c632284110e2614bc03841018012059c5088a35001200540dc88451606212c39485e110461c5c08085bd0d8a06242a982c5045628c2080c009145d01460048645002a014428981e308221c4c038c56f092a0ddc1be85af06e2160c0384051865e1ad40dc8845108e1c5c134810109c60c1c028426f8426005436b80650dba211441187170a8a0a0413481ab145e08dc159827d142209bc04588b717762852137ce7d146109a61818100835700547598a3082031c5c4058b5f0bae2e8c347835d060a132c4b4407180e2112c6e440ed8a5e0334238858307b6041464586af00d9008600480150b9e04043a5871306ee0db4010832f035603b2080c213000608dc0048015049e040424d835d0c1d093e2998ba4846b0bac5d242318d421a7c1a38235074209f467e41ff804e0bd41318f1281cb07fc07241f980ea397c29d8bc5077e0eb425b81f908b905be72986b502de138a110c003042f092c1208217034b10e40d242178e0a1bfc0698dff06da321c1e5420d8ae20edc03a853b006a0d1c12d811f0b2e07e615582cc83d7089412a41e98482092c28282aa83c707ac74441db84b611720e4c4e31c82010a0e2cd33037d02460398090835b15d42228e3483371a7442e4127824e3082048c0910931059e23585250a4e28220a9c16702a628fa0a4c84d0be6212c39488450d4e10d40f440f381e62a4a00cc4ab003103e624a856f076e0f8429b8c5b06d616e41cd8b9b089103ce58b81c51589015e02b8bbe81af182461f40c184c630f2034c0d70541011624888d2806f00dc0344003802a000c017804501f22c4c4be80c10a26149c28d890f15c2035c5a882d8818300bc0048a2b06ba13ec42b86c51efa2c8a022c0c10db63df400180c1001201145018a830a4e146c46c8a7b029226e47018a96808b03040cd81c90a3603cc022835d06b625cc0a4893a808b03040e4851b033606b402286e715d6052603a8148808b06b40cd807504e6095c07980c10392146c0228ae702930b0c73480c7029106b607980c10392146c0cd80030a2603e40ed86e903f206b44e581e315a506b637484b1035a029410689cf01ae2d42106c23d1c9507e649d823d1821078e11e808516a22f545bf41db8d66076c4ef8e031665076e27186df17562d7c1d0823d16a20b644e540f38392066c0798009146a28bc240807500120a743258a308393066c00180c10a2603e40048979144e)) (q (ReplayFast.packedGroup 6 0x2504503850f019217944f68e45038d013601485130022003400780390b2a0cbc01940398aca1c6c38986d50afe0a0c25c82f90b6607cc41387fb04ce3132019c00d0022003c014871b027e0014128801505b60ae445d823d17720232014c0330022003c0028015005100ce38d800c8023003c006800500221c6c2e7871301f200e4289856d0006180c12a802703fe04ec08e401180220cbc006800f000a00542e7871b007200cc14f8a1900d227ea025c54d09e500ce2b686bf02ca0382008c005001e0b6c04988ba801b0024006800f03c600340078005002a0044014c02905722844309804a802300440268005002a014437482fb002a00142a68033174901360d98011000a00542a689fb174a1bac019c237037a053a008c00f000a0054014400d801e00340088a270a4e22ea008c00d002200cc0078005065e092416d832f002a08f4289858f11fe1ba447784bf011900360078005002a00a45138015000a003c0088033005222ec35a8951143a184c0fd86e9174a1b3411b800d0b4d00a601482da8023003c00286d70ae601342898011026e12c41a380950742003c002801505ba022a008c04d0066003c00280110a2615cc00a8e7709620d1c1d082dd146208a41ab80170a4e22aa008c573001e0054197835b047a144c2c788ff138e1ba4008404d801e001416d800505f60054002800f0ae6153403c8062806712cc2b380330a2616345a1800f000a173c040804d004e09545a98002813f09ac6f740818066144c5a883a1001e001400a81b30102022c04ac8950a4e2652045c32f0c5608a44524081806600140d9851316a20e8400a854d04522fa44778a3080670014040800f0116005416d87e9049e211425985670d6a00cc4a8863d1461022e0078005002a173c0408003046e141c70a86c304aa009c09d83eb07d1020e5a183e9077e0eb41fa82cd005902060d98567001e001400a854d00c60b6c03cc015005227ec37581bd145e3afc0f084f680c71534031832f005222a2007c0090e96003a034c6c71e790046087808c801f01e4002800f002201a40a8853280d301a435a853301b2008414881590daa0a7c289815f0dae022c5b08a53057601d473481f70a1e043c0c78ead0bca072c1a481c70106020464d877301e101a62998513007b056406c84b91d2e37e46fe847701990046007807902be001400a801102a20a7c5d28069142221cc438899f066225444fd803d047e08e43d386eb0746137c088865080d32e940148069060e02b44e04011801e01e4002801500221e3c309821310ae1b9c5188069805204044e04011801e001400a8068801f001403c80950a26173c0088015013e184c03a80a7001e31b40518062801f320c0ca800f0325029e2f389d48147380c575851b1631027e289801105960e44001822516ce0a4a04cce1503d5025603c80050b9e004400a8613012a289c50c8c630c9d025600a8613012627544e5864f0dce278a049c0150051023635a81c880f31c6c095820700f2022e161853280f3013c10380050256005474180698a9a2e940318029060e272c4e083ef07d9018e5138a1913f61bac3274051939e00a450e4039840617d409d802704aa0032019c80b0296385c604402986b605aa010c2f5018100463f48df302621b5400a80690006141c16c4005801200143898011002a104413683770e3600843228003008e0b4c014813f0572346c68b800104b21e5c5ec8c75090e344c138831b194e342c07a87f280530054002871306ee0db401080b90022191438d85cf01b603cc2898003049608dc382837104da10440668439041230e45ab810f074210f42ed83e1102611dc30a80ab01460cbc0ab88cc80430014389837706e21c6c13684110172033401086d304d60b4c1ee83cb0156186c2b782010d362122010c0050e36004400a8021027e1c4c1bb826d082202e41698659079600e42b7884905722eda010c7130e360ddc13686bf0ada2d64169819b043a376c159804104e200ca006c7e900050016010800d0da600441368c9d1efa09ac3c78041000a1bf4382864500ce0abc7908371019a355c6e7845b00fa0ca470c81a4800b00147be8c9d008209ac14d802904d617ac00a86d7021601942a28c8f191a361c6b982bd04be31d43cb82df034e03546b18d0303ae1daa002cf7d193a09b42b98d57000a07a2010c00d1efa3274020826b004200a61ef80af04ca01cc391843f18ed00860068f7d046e004405c8029027e005436b810b00ca1514694808b00423d4a014c00d0022327401486fd1f260df2014cf7d193a0104135826d0da610e4019802904ca0f7c295815b02d900ce21c88290ae233bc1db836905ee31e2014c26d04e60ad2006c00d00520f94008801504da09ec058857300661bf4033837d05a60ac404a81a1000a0da2019c2b3056e025421c80051f0a074c0e8837518da321a014c00d0006191415b80990566004405c826d050e00a4028809e805315c421c825d076e307c07e8c6d0531003601981c1002202e414d80150dae173c120824b005210ac2ba809b17ba018c78e8659041601e416983770dea1bec1d38141001a0aac0ef808d07ee3e8c22c408d8976003436a8319019a0a3408283ab037e1564410407980ca15146c38d9f1a060b0406a808c80c7092c12081db013615d432283b71816) (ReplayFast.packedGroup 6 0x2408a826b0a26151427b80af0d56001c79f8a0b0c923e2441382c7167e02fc02f86348023002438681151d3e0042030c00d0012004c09f80050d6a1c3408a80690536191474f850f0ebe01e40358c9d00c201f403284f707be01bc24f407d84d617ac5d78bb31a22346415e825f0efe31d42ad8797066a0b7c0d38181019e34340a3871d0ed63d2a03cc009022a04fc32c817100f20b54695407982e2002408a8e9f0d6a13943228513003e3ce459f401f803e3e9a034c00d0026001403480090e1a045409f86b50b9e014e035805300e7019427b86970d4a0162029c06b0f1e0cec3698baf176601640ff82971a2a042c02f836100a501666ab86d3001213dc05783df1efa1aac35685cb181a3d6402c81c280d709ac2a28d5709ee02bc1ef85cb000e3cfc40e8f7902b61f246e7806f0bf101a6002870d014d014635a80f704522eac55f40359f5e3eda008c6b509c61b7c0078edb1da20f4c0088fb68057245401a86211f4200aa01ac9150b7a39ac02884c7098a00d451b401f80561ad427187a10a1e17a401185d30d9d003e35a803302423e9c1d28a86801b1c34002800d16ce1e3c6da827d02e2003a006c005001a006e6388371092202e433c864900d500360098005001a01a400d801f0fd201a200fc009000a0cec35a817109c61b7c00f84b307a23e7c2028967167d006e03487e90da615c400481ff076e006c12e806306d101a619d80690b9e1ad40b884f309e220cc2be8b3f16822ce454e81f50b7e08a418883d880d301a436981ff00f232741398073085d01e613586d30b9e01ac3248617059e3cfc78981ef04e901ae77e800e805b355c36981ff04d6002400d8439005a09540318277083e0fd4189400d800a0cec00980090d6a15cc27186df001a01ac03c87e9003f173c59f8a3715e22c3459c81f5177e0bfc00f40798fd20f44045809080d701e43f486d30ae607fc03580951a620edc6ab8f8500c600b203cc6bf0dda12cc0f387e9076e01e2006c00506761ad427186df0026028c00685cf0d6a01f462583a103ea08b203ec579163a248c5a08af1153a14745e6400d8b9e0cec35a84e30dbe1afc03e8093001a312c1d083ad08be16ec0fa85d4801b003404580a70152020c40b81d10f7e02aa041c3e9050a020a055c2b5056e089416940a98646019c1ba8e8f039e0ad2053c9e9167e2d040f88b388147004c034826b0da615cc0ff8d570146006c04f845d0872103433b8f84814b28944e9823d0679028e6ab855e813314bc01c408d8012023204bc71b0e2636bc312405793d22cfc4c58a3700ae29c204ac4b709a2134c1b48097197d02461db87e9096606cc03c826306460dc422c8675015207440488178812704d4081408d8e36036a045cf69001901e61f484b30ace34c4091802d083604b410283e3035a1f4c224406b84b611741e1813506cd01a613584f7015e062c7c48006803709ac369801b00de0efc78982770d5e384a031c2f701f6027a00fc6c90271004e009801f042a002438d80750a82038c06b819680af08f402b405d899a377c2538eb8805728cc3108a2c803f0024002801f0e1a3e1c015836d16ce36d413e8ecf02e228dc027c30306ba260c4bf89870c42058a021c0051c7a28da015c70d0012001451b835514e10086010899d06ae27e2010c35b06aa26ba00fc5cf1f0e01d40098009009a010c5e9849701723e8c2488021005638ac00f86788087004c0268f870e1a00140278b1d0e1a00240028a37000a2ce402e8b6704fa05c474f85a50086188459d405d8b9e0cec0fa80438d6a138c3f785bd00860c1c5ae8af0809f0014567404d80ea002406c804f1cd20b0c29a8211007a0274066814307b620ac22083fa808b081c093403780ba1a2c3468bc90bb100d60218307035100a611e8307137e02d44db40238d6a139427185ad0fde00a41e98022805328cc6338aca80472b0c6338a2c80271d2c01a8013017204bc2e78021801201d45e9858504a900362b3800c802700d4002815f066a156c39a812b0026083408f812f00c6057c144865902e201d401080230af216246c6806b198d008e29d8391028a0a3c5b34013806a00140af83350ab61cd4009806302be008c32c81710fd201d416583b70af216246cc8037198d008e2b8812f00460dc422c853b0309008e1358dc11e963bbc3548187009a0582009c12b006a04bc052811f021e018c002815f066a156c39a8e9f1f0e19640b880750042004c2bc858900d1004e29d80630b9e00242b38391028a00a417a826316ce279c009802306ca02643108230806b04ac03c80350e22011431f8c7104fe37fc040c5fd05a5011600485cf0a7601d45e982791f46098c7ac804480f3018c002815f066a156c39a807902be0a2429d80751cd219640b88b430b1215e46638d8d0cb634b203cc03500c600140af83350ab61cd4095853b00ea39a45a181970b1215e40748c9d0cb205c4034ccc70fe6341a031c53d10790086010821f07ae00b2028c6b51b9a2eac1838a2c809b04bc35f83b109aa116c0aa809e80671ad427285ad16be023451640298d6a138c3d084e50b5a01d4004839108f2098c1d08277046e176434885bd061228b2008c23d13d1003e2d28b3e801b12cc33a4005801200a40028011001e003438d82510d6a0134019832f02fa05dc2928991155a))) (q (q (ReplayFast.packedGroup 6 0x2c94043870500ce2a24119841109122bdc21f84750861004e5f180128033280451c8a91136e2a5417485f6802f1af40154013892a076432083b90b6e1b8a005c0130016006435980051b6a125c2cc8669143e274453f832f12023a645e98977046e0ea402a40138026008401b80130daa279c0058017003200b400a86b30e1a007c2ae803517d2139400d85e302ce26f40a9832f01be2412009c00b006e005c00c80130311005e00b822705f6090a009c031005a14cc009801502d2215a01bc00b00230014589400b801616640058019002a1acc00886d5005a00844f38be9006a078c03d403580421b5435e87e909620ef462f864d043614ac0178c4b0df2023c04e81e48023002c00c80150d6600b41098011146a2864517851b0dba21144118c6300b613cc17d861280230064197800b005a084c00a8011139623d41ad8031155601240624011865e00b410980150a361b744228717002224840188037159900460168213002a146c36e884d0be6211401a8cb503ee004201ac02d0426005428d86dd108a1c5c19786b3006a00c401b8ed71d16270201bc0150c3e327c182864f0dce2fa472981b3130900d600a88a911b20d6c32083b91f86193c05d869f017a2fa2016c6bd0da6355c5f18bff04d6170c72b802d005d002e3868005006a008400540358032005400289db14560d6c27d864f15c100ce3868023800a002a00cc0190b3200a200cc0190e1a28da00cc0250e1a009c2f880250032008629a804d007a0b6200cc70d02e2006401086b9004500b604f83250bde080408387d880571b4c5ff826b0b86395c10081fc804b1c3451b80290e1a00b401286d301ba355c13585470bdd009603a86b91c7a009401540318a760f140948e091aae188c2e18245094100b635c80a100420e2c050802b82e2008e59f8efd00462ce2014c70d004f0014596400b801628aa011c5c10c71007e481832f144100762f180de80372c5c52c86c51e79004e36386c515ad004635c837506da2fa4025400b921e0cbc596400792fa28ac08c8abc800b0014003800b05c600243888db518e200841b8863f08d1003661d802106da235471d894e80170024002870d146e001c005870d000a0d54006836d14e100361ae830506aa0c0c386829b002600141ba8a7105e62d9c636878f04fa05c432c804f035e07340e7832b1a3a347c6878001057e09c43a480311951002e003870d0012010a003c00700160e0400980070016083c1718009000a004400681148023001c005838100160b8c00280071b6a0cec38980090d6a143c27185e90f420a941b8801b0022125c3d18ed9007e1c14289820902f5006e0098007001600362e7856d011a00b400e400b800e1c6c38680070e26004c00480050d6a0ddc1b0836d0676002c08a84f1012e22144c58a370226232c47e819d0689002e00280070e1a002c389837706da0cec1be81f706c2002435a850f09c613c42f287a1110a29c451b81570f9608dc13e82b100fe072c4c5400b8e1a004c0048005124628dc00581131315002e002800900261c342e780191d3e1ad427187a10016004402b800d0a1e17a400d826b003e08f43678513004d007e4d78157046e3df200dc70d0b9e07d200cc9e70daa0282006c6b509c61e8428785e9001a01742e98157119625740c68a48801f1b5429780390ac5003645c894f031a285a005c5cf000e004c2b6808d005a004c003870d0012001429b82fd146e1ad419d84e30f420034005823d02ae29b43108a648017002c4f2400d8d6a0cec27186df0f4202dc4f44007800a001c1718db50035001e003800d0026001435a80290e1a3a7c27186df003e1e3c7be8237001e2b3c00c8177098e2e3448d40198d6a138c36f8be5021e002401b8e0b074200647db811711ad00662ba809b0852208401d81df01960712007c2370d6a138c3d08009067a003c011802b0a460064630402b8d6a138c3d0850f0bd2002407b8bbd0d9e0e847db803b1435008e50781571481007e00280070e1a3a7c35a84e30dbe00a4006801300120b54011801f074200240878033122a00ac01d8035024900ee2b58bdd01360f94410822503be092c0d84033941e2b2c7d78ac2803f2b3c0048023003e0e94019823707ca2a72014c007001a004c00480050e1a029c0148acf1246045c51b402984d60bec5f485cf0d6a138c3d0850f0bd20024008803b007e144c014403f899e3edc1d28e0d0d9d00ee007805280530194013c0af0d2e080402c400f84d600240318b85007e09da003c013000e003c638887d0c7e0dc46eb844b0155003e00980090b9e003c369826b1efa32740208255004e09940ff400f801a004c002800705c636d424b8009022a04fc19d86650d6a02cc27180010f420294008800f18c2148c4de823d0033055c465400f8d6a138c3d08009001e06a407b86931f6e174c1844011941e290421989be801f01dc0048d1b00a200cc06a8fb70ba200ec15482e7005208ec4df886b0f2e0e1400c4007801a004c0028061000e003c369826b1aae32747be882900de0aac22d8eeb013e02ac6e287be801f0014009800d00c2001c004870d022a3a7c007823702fd001e00886cb0f1e0cec2e78009022a04fc35a850f09e217a42be800700e61b2c3c7833b0da6173c5d78bb300b207fc14b8d1500be0fb409980f6800f) (ReplayFast.packedGroup 4 0x10540a440178a22145455d4015801a00040fc8013000e00340008005042e000c59640138a860032003c00d0e9600040068013001a000410682890a8600145708005000e14445964007986e00145968abd000e07d479d40138aea026c32282071d9e011415b8b6503ba0db4120811b0455003e321871302e60ddc2088080801b0004019824d0c8602ec1238f97050e1a7c005c173017a0a62000c00b0e96002c000800d03060062006c00b0e36002c00680990002004c00580190e26005436b86b31b5e0a7c00b821317d2006a006c001001a000c00580190d7a094c122801d0daa02342b1813f0a5e003c37b85df0bba3bdc03685ef0d5e0e7c7538104801f02ec0dd800e803b000400580190e26005436b86b31b5e294c14f8013002e084c00dc85709ca022477181b7080200744714013801600041e38018801b002c38d800b0036003400d80130015006e00080198dae008a007c2f701a5003629786d50c15000600587130036139c298800d0e36007c29783c7001e17c401c8c6b0aaa0a9c0b8865909da045409f8d2b004a04f4000898b02e2009c0428a39033a0062013c8a7029a05f4064402582e22c1457f89cd0446294200fc00b003614c4013401b801600940c180251b6a002c10782e3000a28a456f897b14ba0ba43d184971db2)) (q (ReplayFast.packedGroup 2 0x32403883bb15ed002e000800b002209340064011800e0084019400b8002001c0148643049a1b5405d8247050e002a003c00701720002006ceb1005d001e000800706020032003c00d0e9600145958013002a001c006815f00020014144801115c2001400b8005165a2af44408a2b03ea2a2c61b86dd094e) (q (ReplayFast.packedGroup 1 0x140078003008e09041258ddb01d9003e0008071000d00360cc800e800b001c00580010e96023429881150e260ddc1b6837d03ee31ac002897b14ba) (ReplayFast.packedGroup 0 0x4800b0e36001c00580010e2610441bb8371001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30755 : (runProg 6 (evenMask 217) (s30755,get4 s30755 0) p30755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,Z5371,Z780,Z780⟩,⟨(R (R u100 Z1869 100) u116 116),Z6348,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2634⟩,⟨⟨Z261,(R (R Z4689 u63 63) u127 127),Z261,Z261⟩,⟨Z1034,Z5736,Z1034,Z1034⟩,⟨Z2044,Z6672,Z2044,Z2044⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),(R (R Z5831 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2225,Z7031,Z2225,Z2225⟩,(R u126 Z3204 126)⟩,⟨⟨Z568,(R (R Z5050 u63 63) u127 127),Z568,Z568⟩,⟨(R u1 Z1663 1),Z6048,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7684,Z2429,Z2429⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5398,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u69 69),Z6432,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2667⟩,⟨⟨(R Z296 u69 69),Z4778,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1079,Z5755,Z1079,Z1079⟩,⟨(R u100 Z2075 100),Z6723,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z472,(R (R Z4902 u63 63) u127 127),Z472,Z472⟩,⟨(R u91 Z1387 91),Z5855,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2254,(R Z7150 u116 116),Z2254,Z2254⟩,Z3324⟩,⟨⟨Z615,Z5224,Z615,Z615⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨Z2484,(R Z7852 u116 116),Z2484,Z2484⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z5549,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,(R Z6504 u88 88),Z1957,Z1957⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z319 71),Z4818,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5780,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6875,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z490,Z4942,Z490,Z490⟩,⟨Z1464,(R (R Z5872 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u100 Z2286 100),Z7237,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3376⟩,⟨⟨Z652,(R (R Z5276 u63 63) u127 127),Z652,Z652⟩,⟨(R u100 Z1754 100),Z6180,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2518 57),Z3620⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z943 u27 27),(R Z5577 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),Z6608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z343 7),Z4863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z5806 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,Z6897,Z2186,Z2186⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z548,Z5010,Z548,Z548⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2346,(R Z7397 u116 116),Z2346,Z2346⟩,Z3443⟩,⟨⟨(R Z704 u94 94),(R Z5308 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,Z6260,Z1805,Z1805⟩,(R Z2607 u116 116),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z797,Z5375,Z797,Z797⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,Z2652⟩,⟨⟨Z269,Z4735,Z269,Z269⟩,⟨Z1047,Z5741,Z1047,Z1047⟩,⟨(R Z2055 u36 36),Z6688,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,Z5835,Z1313,Z1313⟩,⟨Z2237,(R Z7036 u116 116),Z2237,Z2237⟩,(R u126 Z3301 126)⟩,⟨⟨Z577,(R (R Z5055 u63 63) u127 127),Z577,Z577⟩,⟨(R u1 Z1674 1),Z6068,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7729 u88 88),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5406,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6448,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z303 7),(R (R Z4783 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1088,Z5759,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2960 121)⟩,⟨⟨Z478,Z4926,Z478,Z478⟩,⟨(R (R u91 Z1391 91) u92 92),Z5860,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2269,(R Z7168 u116 116),Z2269,Z2269⟩,Z3335⟩,⟨⟨Z623,Z5230,Z623,Z623⟩,⟨(R Z1735 u36 36),Z6144,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2493,Z3583⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z5557,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1972,(R Z6520 u88 88),Z1972,Z1972⟩,Z2825⟩,⟨⟨(R u71 Z329 71),Z4823,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u46 46),Z6884,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z500,Z4947,Z500,Z500⟩,⟨Z1472,Z5926,Z1472,Z1472⟩,⟨Z2308,Z7278,Z2308,Z2308⟩,Z3385⟩,⟨⟨(R Z677 u46 46),Z5283,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,(R u121 Z2547 121),Z3644⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4047 u63 63) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5581 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2007 71),(R Z6624 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2885⟩,⟨⟨(R u71 Z364 71),(R (R Z4867 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5812 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6903,Z2194,Z2194⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z553,Z5016,Z553,Z553⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),(R Z6024 u116 116),(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,⟨(R u126 Z2382 126),(R (R Z7520 u88 88) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3454⟩,⟨⟨(R u7 Z714 7),(R (R Z5312 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1848 100),Z6276,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2612 u116 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z801 96),(R (R Z5381 u63 63) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1894,(R Z6395 u116 116),Z1894,Z1894⟩,Z2658⟩,⟨⟨Z288,Z4749,Z288,Z288⟩,⟨(R Z1070 u69 69),Z5745,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2062 100),Z6700,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z2946 57)⟩,⟨⟨Z447,(R Z4894 u117 117),Z447,Z447⟩,⟨(R Z1339 u94 94),Z5841,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,Z7103,Z2241,Z2241⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R Z593 u92 92),Z5198,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),Z6087,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z7792 u116 116),Z2454,Z2454⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6468,Z1931,Z1931⟩,Z2735⟩,⟨⟨(R u7 Z308 7),Z4792,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5768,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),(R Z6791 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2964 121)⟩,⟨⟨Z482,Z4931,Z482,Z482⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R Z5864 u117 117),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2274,Z7179,Z2274,Z2274⟩,Z3352⟩,⟨⟨Z632,(R (R Z5234 u63 63) u127 127),Z632,Z632⟩,⟨Z1743,Z6155,Z1743,Z1743⟩,Z2502,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z5564,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1976,Z6576,Z1976,Z1976⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z335 7),Z4854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5792 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z6888,Z2164,Z2164⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z518 u27 27),(R (R Z4951 u63 63) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1496 u94 94),Z5960,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2320 u46 46),(R Z7290 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3422⟩,⟨⟨Z683,Z5292,Z683,Z683⟩,⟨(R Z1790 u36 36),Z6220,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2570,Z3651⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4309 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z999 84),(R (R Z5586 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2016 71),Z6640,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z386 u88 88),Z4873,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u121 Z1271 121),(R (R Z5816 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,Z6911,Z2202,Z2202⟩,(R u62 Z3183 62)⟩,⟨⟨Z557,Z5022,Z557,Z557⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6031,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u126 Z2391 126),Z7620,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨(R u7 Z722 7),Z5333,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1855 100),Z6292,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2623,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u79 79),(R (R Z5389 u63 63) u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1899,Z6416,Z1899,Z1899⟩,(R Z2662 u116 116)⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨(R (R Z1075 u69 69) u117 117),Z5750,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2069 100),Z6713,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2950 121)⟩,⟨⟨Z459,(R Z4898 u117 117),Z459,Z459⟩,⟨(R u91 Z1381 91),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2246,(R Z7124 u88 88),Z2246,Z2246⟩,Z3319⟩,⟨⟨Z599,Z5203,Z599,Z599⟩,⟨(R u65 Z1701 65),Z6108,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z7816,Z2472,Z2472⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z871,Z5540,Z871,Z871⟩,⟨Z1951,Z6484,Z1951,Z1951⟩,(R Z2744 u54 54)⟩,⟨⟨(R u7 Z314 7),Z4797,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z5773 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z6818 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z486,Z4935,Z486,Z486⟩,⟨Z1450,(R (R Z5868 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u100 Z2282 100),(R Z7204 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3359⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5267 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),(R Z6163 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2506,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5571 u63 63) u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1986 7),Z6592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z4858 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5799,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,(R u28 Z3081 28)⟩,⟨⟨(R u91 Z529 91),(R Z4975 u117 117),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u62 Z1510 62),Z5976,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2336,Z7389,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R Z699 u94 94),Z5301,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1794 100),Z6240,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2585 u54 54),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4595,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5723,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z6656,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2927 u88 88) u116 116)⟩,⟨⟨(R u1 Z398 1),(R Z4879 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5827 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6968,Z2219,Z2219⟩,(R u126 Z3198 126)⟩,⟨⟨(R u28 Z563 28),(R (R Z5041 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6041,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2402,(R (R Z7641 u88 88) u116 116),Z2402,Z2402⟩,Z3498⟩,⟨⟨Z762,Z5338,Z762,Z762⟩,⟨(R (R u100 Z1865 100) u116 116),Z6316,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2630,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u32 32),(R (R Z5372 u63 63) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6352,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2635⟩,⟨⟨Z264,(R (R Z4707 u63 63) u127 127),Z264,Z264⟩,⟨Z1038,(R (R Z5737 u63 63) u127 127),Z1038,Z1038⟩,⟨(R Z2052 u36 36),Z6676,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),(R Z5832 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2226,(R Z7032 u116 116),Z2226,Z2226⟩,(R u126 Z3205 126)⟩,⟨⟨Z573,(R Z5052 u117 117),Z573,Z573⟩,⟨(R u1 Z1666 1),Z6052,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z7687 u116 116),Z2432,Z2432⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5400,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6436,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2668⟩,⟨⟨(R Z297 u69 69),Z4779,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1081,Z5756,Z1081,Z1081⟩,⟨Z2080,Z6725,Z2080,Z2080⟩,(R u121 Z2957 121)⟩,⟨⟨Z473,(R (R Z4903 u63 63) u127 127),Z473,Z473⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5856 u63 63) u127 127),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2255,Z7158,Z2255,Z2255⟩,Z3326⟩,⟨⟨Z618,Z5226,Z618,Z618⟩,⟨Z1720,Z6124,Z1720,Z1720⟩,Z2485,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R (R Z5550 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1963,(R Z6508 u88 88),Z1963,Z1963⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z321 71),Z4819,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5781,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,(R Z6879 u116 116),Z2131,Z2131⟩,Z3018⟩,⟨⟨Z491,Z4943,Z491,Z491⟩,⟨Z1469,Z5890,Z1469,Z1469⟩,⟨(R u100 Z2288 100),Z7262,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3378⟩,⟨⟨Z654,Z5278,Z654,Z654⟩,⟨Z1756,Z6184,Z1756,Z1756⟩,(R u121 Z2535 121),Z3632⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4021,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5578,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1995 7),Z6612,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z344 7),(R Z4864 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u32 32),(R Z5807 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u28 Z549 28),Z5012,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6012,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2347,(R Z7484 u116 116),Z2347,Z2347⟩,Z3446⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z6264,Z1817,Z1817⟩,(R Z2608 u116 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z798 96),Z5376,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,Z2655⟩,⟨⟨Z270,Z4737,Z270,Z270⟩,⟨Z1049,(R (R Z5742 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z2056 u36 36),Z6692,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4888 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5836 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2238,(R Z7051 u116 116),Z2238,Z2238⟩,(R u126 Z3302 126)⟩,⟨⟨Z579,(R (R Z5056 u63 63) u127 127),Z579,Z579⟩,⟨(R u1 Z1675 1),Z6076,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z7730 u88 88) u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z5407 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z6452 u88 88),Z1924,Z1924⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z304 7),Z4785,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u54 54),(R (R Z5760 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2093 57),Z6752,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z479,Z4927,Z479,Z479⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5861 u63 63) u127 127),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u100 Z2270 100),Z7169,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3337⟩,⟨⟨Z624,(R Z5231 u117 117),Z624,Z624⟩,⟨(R u100 Z1739 100),Z6148,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2495,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z5558 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1973,(R Z6524 u88 88),Z1973,Z1973⟩,Z2826⟩,⟨⟨(R u71 Z332 71),Z4824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5786,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),Z6885,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z514 u27 27),(R Z4948 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,Z5930,Z1485,Z1485⟩,⟨Z2310,Z7284,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R Z678 u46 46),(R (R Z5284 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1787 u36 36),Z6208,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2548 121),Z3645⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4245,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u71 Z2010 71),Z6628,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2888⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z554 28),Z5018,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6028,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u126 Z2384 126),(R Z7562 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨(R u7 Z716 7),Z5329,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),Z6280,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2613,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z5383,Z802,Z802⟩,⟨Z1895,Z6400,Z1895,Z1895⟩,Z2659⟩,⟨⟨Z289,(R (R Z4750 u63 63) u127 127),Z289,Z289⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5746 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2064,(R Z6704 u116 116),Z2064,Z2064⟩,(R u57 Z2947 57)⟩,⟨⟨Z452,Z4895,Z452,Z452⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5842 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2242,(R Z7105 u116 116),Z2242,Z2242⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R Z596 u92 92),Z5199,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R Z7794 u116 116),Z2459,Z2459⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5415,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6472,Z1937,Z1937⟩,(R Z2740 u54 54)⟩,⟨⟨(R u7 Z309 7),Z4793,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5769,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z483,Z4932,Z483,Z483⟩,⟨(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32)⟩,⟨(R u100 Z2276 100),Z7185,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3353⟩,⟨⟨Z635,Z5258,Z635,Z635⟩,⟨Z1744,Z6156,Z1744,Z1744⟩,Z2503,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5565 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z336 7),(R Z4855 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5795 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z6889,Z2166,Z2166⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z519 u27 27),Z4972,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1498 u94 94),Z5964,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2323,Z7329,Z2323,Z2323⟩,Z3424⟩,⟨⟨Z689,Z5296,Z689,Z689⟩,⟨Z1791,Z6224,Z1791,Z1791⟩,Z2576,Z3661⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4311 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5710,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u71 Z2018 71),Z6644,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z387,Z4874,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5818,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2206,Z6912,Z2206,Z2206⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z5028 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1642 96),Z6032,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2393 126),(R Z7628 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),Z5335,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1857 100),Z6300,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2625,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5395,Z811,Z811⟩,⟨Z1902,Z6420,Z1902,Z1902⟩,(R Z2663 u116 116)⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨Z1076,(R (R Z5751 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2072,Z6717,Z2072,Z2072⟩,(R u121 Z2951 121)⟩,⟨⟨Z467,(R Z4899 u117 117),Z467,Z467⟩,⟨(R u91 Z1384 91),Z5850,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,(R (R Z7126 u88 88) u116 116),Z2248,Z2248⟩,Z3320⟩,⟨⟨Z602,Z5205,Z602,Z602⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7849 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,(R (R Z5541 u63 63) u127 127),Z873,Z873⟩,⟨Z1954,(R Z6488 u116 116),Z1954,Z1954⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z4798 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z6857,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z487,(R (R Z4936 u63 63) u127 127),Z487,Z487⟩,⟨Z1455,(R Z5869 u117 117),Z1455,Z1455⟩,⟨(R u100 Z2283 100),Z7224,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3372⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5268,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1751 100),Z6168,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2507,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z5573 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6596 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u7 Z340 7),Z4859,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u88 88),Z5800,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z6894,Z2180,Z2180⟩,(R u28 Z3091 28)⟩,⟨⟨(R u91 Z535 91),Z4976,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 Z1518 62),Z5984,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2342,Z7392,Z2342,Z2342⟩,Z3430⟩,⟨⟨(R Z701 u94 94),(R (R Z5302 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1796 100),Z6244,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2586 u54 54),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R Z5724 u63 63) u127 127),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2023 71),Z6660,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2928 u88 88)⟩,⟨⟨(R u65 Z415 65),Z4880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5828 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6980 u116 116),Z2220,Z2220⟩,(R u126 Z3200 126)⟩,⟨⟨Z564,Z5045,Z564,Z564⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z6043,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R Z2425 u63 63),Z7664,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3500⟩,⟨⟨Z771,(R (R Z5339 u63 63) u127 127),Z771,Z771⟩,⟨(R u100 Z1866 100),Z6324,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2631,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z5373,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1871,Z6356,Z1871,Z1871⟩,Z2637⟩,⟨⟨Z267,(R Z4709 u117 117),Z267,Z267⟩,⟨Z1044,Z5738,Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6680,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z427 65),(R Z4885 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),(R Z5833 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2233,(R Z7034 u116 116),Z2233,Z2233⟩,(R u126 Z3207 126)⟩,⟨⟨Z574,(R (R (R Z5053 u63 63) u117 117) u127 127),Z574,Z574⟩,⟨(R u1 Z1668 1),Z6056,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2438,(R Z7727 u88 88),Z2438,Z2438⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5401,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6440,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z2671⟩,⟨⟨(R Z298 u69 69),(R Z4780 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1082,(R Z5757 u117 117),Z1082,Z1082⟩,⟨Z2083,Z6726,Z2083,Z2083⟩,(R u121 Z2958 121)⟩,⟨⟨Z476,Z4921,Z476,Z476⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5858 u117 117),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2258,(R Z7161 u116 116),Z2258,Z2258⟩,Z3328⟩,⟨⟨Z620,Z5228,Z620,Z620⟩,⟨Z1729,(R Z6128 u88 88),Z1729,Z1729⟩,Z2487,Z3581⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z5551,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1969,(R Z6512 u88 88),Z1969,Z1969⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z322 71),Z4821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z6881 u116 116),Z2145,Z2145⟩,(R u57 Z3020 57)⟩,⟨⟨Z492,Z4945,Z492,Z492⟩,⟨Z1470,Z5902,Z1470,Z1470⟩,⟨Z2291,Z7266,Z2291,Z2291⟩,Z3382⟩,⟨⟨Z657,Z5280,Z657,Z657⟩,⟨Z1758,Z6188,Z1758,Z1758⟩,(R u121 Z2541 121),Z3633⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4023,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z947 84),Z5579,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),Z6616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2878⟩,⟨⟨(R u71 Z361 71),Z4865,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5809,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2188,(R Z6899 u116 116),Z2188,Z2188⟩,Z3124⟩,⟨⟨Z551,Z5014,Z551,Z551⟩,⟨(R (R (R Z1576 u27 27) u32 32) u63 63),Z6016,(R (R (R Z1576 u27 27) u32 32) u63 63),(R (R (R Z1576 u27 27) u32 32) u63 63)⟩,⟨(R u126 Z2377 126),(R Z7486 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3447⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1845 100),Z6268,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2610 u116 116),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5379,Z799,Z799⟩,⟨Z1888,Z6388,Z1888,Z1888⟩,Z2656⟩,⟨⟨Z271,Z4745,Z271,Z271⟩,⟨Z1051,(R Z5743 u117 117),Z1051,Z1051⟩,⟨(R u100 Z2057 100),(R Z6694 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2943 57)⟩,⟨⟨Z436,Z4892,Z436,Z436⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5837 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2239,Z7078,Z2239,Z2239⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z581,Z5194,Z581,Z581⟩,⟨(R u65 Z1689 65),Z6080,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7731 u88 88),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z851 65),Z5410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6460,Z1925,Z1925⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u7 Z305 7),Z4789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5764 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z6762 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z480,Z4929,Z480,Z480⟩,⟨(R u91 Z1393 91),(R (R Z5862 u63 63) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2272,Z7171,Z2272,Z2272⟩,Z3341⟩,⟨⟨Z625,Z5232,Z625,Z625⟩,⟨(R u100 Z1740 100),Z6152,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2500,Z3586⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z5562 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1974,(R (R Z6528 u88 88) u116 116),Z1974,Z1974⟩,Z2848⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4825 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1149 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),Z6886,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3047 121)⟩,⟨⟨Z515,Z4949,Z515,Z515⟩,⟨Z1487,Z5942,Z1487,Z1487⟩,⟨Z2313,Z7287,Z2313,Z2313⟩,Z3388⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨(R Z1788 u36 36),Z6212,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2556 u117 117),Z3647⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4249 u63 63) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u91 Z958 91),Z5584,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2012 71),Z6632,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2897⟩,⟨⟨(R u71 Z367 71),Z4871,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z5814,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6906 u88 88),Z2198,Z2198⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z555,Z5019,Z555,Z555⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6029,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u126 Z2386 126),(R Z7566 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458⟩,⟨⟨(R u7 Z719 7),Z5330,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1851 100),Z6284,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2619,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z803 96),Z5387,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1897,Z6404,Z1897,Z1897⟩,(R Z2660 u116 116)⟩,⟨⟨Z290,Z4768,Z290,Z290⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5748 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2067 100),Z6708,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2948 57)⟩,⟨⟨Z453,Z4896,Z453,Z453⟩,⟨(R u91 Z1378 91),Z5845,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,Z7114,Z2243,Z2243⟩,Z3317⟩,⟨⟨(R Z597 u92 92),Z5201,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1698 65),Z6100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z7796 u116 116),Z2461,Z2461⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R (R Z5416 u63 63) u127 127),Z859,Z859⟩,⟨(R (R Z1948 u46 46) u54 54),Z6476,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2741 u54 54)⟩,⟨⟨(R u7 Z310 7),Z4794,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5771,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),(R Z6795 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z484,(R Z4933 u117 117),Z484,Z484⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z5866,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R u100 Z2277 100),(R Z7200 u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3355⟩,⟨⟨Z644,Z5260,Z644,Z644⟩,⟨Z1746,Z6160,Z1746,Z1746⟩,Z2504,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z5566,Z915,Z915⟩,⟨(R u7 Z1981 7),Z6584,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2857⟩,⟨⟨(R u7 Z337 7),Z4856,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5796,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z6890 u88 88),Z2171,Z2171⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u91 Z522 91),Z4973,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u62 Z1507 62),Z5968,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2332,Z7340,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z691,(R (R Z5297 u63 63) u127 127),Z691,Z691⟩,⟨(R u100 Z1792 100),Z6232,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2581 u54 54),Z3663⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4390,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5715,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z6648 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2907⟩,⟨⟨(R u1 Z389 1),(R (R Z4875 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5822 u63 63) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2207,Z6926,Z2207,Z2207⟩,(R u126 Z3195 126)⟩,⟨⟨Z561,Z5031,Z561,Z561⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z6036,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z7629,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3473⟩,⟨⟨(R u7 Z725 7),(R Z5336 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1859 100),Z6304,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2626,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z5396 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,Z6424,Z1908,Z1908⟩,(R Z2664 u116 116)⟩,⟨⟨(R Z294 u69 69),Z4775,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1077,(R (R Z5752 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u100 Z2073 100),Z6719,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2954 121)⟩,⟨⟨Z469,(R (R (R Z4900 u63 63) u117 117) u127 127),Z469,Z469⟩,⟨(R u91 Z1385 91),(R (R Z5852 u63 63) u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2249,(R Z7127 u88 88),Z2249,Z2249⟩,Z3321⟩,⟨⟨Z609,Z5206,Z609,Z609⟩,⟨(R u65 Z1704 65),Z6115,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7850,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z5542,Z882,Z882⟩,⟨Z1955,Z6492,Z1955,Z1955⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z316 7),Z4816,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z6858,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z488,Z4938,Z488,Z488⟩,⟨Z1459,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2284,(R Z7227 u88 88),Z2284,Z2284⟩,Z3373⟩,⟨⟨(R Z650 u69 69),Z5270,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1752 100),Z6172,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2509 57),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z5575,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),Z6600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u7 Z341 7),Z4861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R (R Z5801 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2183,Z6895,Z2183,Z2183⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z541 u79 79),Z4977,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1519 62),(R Z5988 u88 88),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2344,(R Z7393 u116 116),Z2344,Z2344⟩,Z3433⟩,⟨⟨(R Z702 u94 94),Z5305,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1797 100),Z6248,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2593,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4633 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5730,Z1023,Z1023⟩,⟨Z2024,Z6664,Z2024,Z2024⟩,(R (R Z2929 u88 88) u116 116)⟩,⟨⟨(R u65 Z418 65),Z4881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5829,Z1288,Z1288⟩,⟨Z2222,(R Z6987 u88 88),Z2222,Z2222⟩,(R u126 Z3201 126)⟩,⟨⟨(R u28 Z565 28),(R (R Z5046 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z6044,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨(R Z2427 u63 63),Z7682,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3501⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨(R (R u100 Z1867 100) u116 116),Z6328,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2632,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z796 96),Z5374,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1877,(R Z6360 u88 88),Z1877,Z1877⟩,Z2651⟩,⟨⟨Z268,Z4734,Z268,Z268⟩,⟨Z1046,Z5740,Z1046,Z1046⟩,⟨Z2054,(R Z6684 u116 116),Z2054,Z2054⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z428 65),Z4886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z7035,Z2236,Z2236⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z576,Z5054,Z576,Z576⟩,⟨(R u1 Z1672 1),(R Z6060 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u79 79),(R (R Z7728 u88 88) u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5402 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6444 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2677⟩,⟨⟨(R u7 Z302 7),Z4782,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1087,Z5758,Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R Z6746 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2959 121)⟩,⟨⟨Z477,Z4923,Z477,Z477⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2261,(R Z7165 u116 116),Z2261,Z2261⟩,Z3333⟩,⟨⟨Z621,Z5229,Z621,Z621⟩,⟨(R Z1734 u36 36),Z6136,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2489,Z3582⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z5552,Z897,Z897⟩,⟨Z1971,(R Z6516 u88 88),Z1971,Z1971⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 Z328 71),(R Z4822 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5784 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6882,Z2151,Z2151⟩,(R u57 Z3021 57)⟩,⟨⟨Z493,Z4946,Z493,Z493⟩,⟨Z1471,Z5906,Z1471,Z1471⟩,⟨Z2295,Z7267,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R Z675 u46 46),(R Z5281 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1763,(R Z6192 u88 88),Z1763,Z1763⟩,(R u121 Z2542 121),Z3642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4045 u63 63) u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u91 (R u84 Z948 84) 91),(R (R Z5580 u63 63) u127 127),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u7 Z1997 7),Z6620,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2884⟩,⟨⟨(R u71 Z362 71),Z4866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5810 u63 63) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u28 Z552 28),Z5015,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6020,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2380 126),(R Z7510 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R (R Z5311 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1846 100),Z6272,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2611,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z800 96),Z5380,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1893,Z6392,Z1893,Z1893⟩,Z2657⟩,⟨⟨Z287,Z4748,Z287,Z287⟩,⟨Z1054,Z5744,Z1054,Z1054⟩,⟨(R u100 Z2061 100),(R Z6696 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,(R (R Z4893 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5839 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2240,Z7094,Z2240,Z2240⟩,(R u126 Z3304 126)⟩,⟨⟨Z585,Z5197,Z585,Z585⟩,⟨(R u65 Z1692 65),Z6084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7732 u88 88) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z5411 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6464,Z1928,Z1928⟩,Z2731⟩,⟨⟨(R u7 Z306 7),Z4790,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5766,Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z6767,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z481,Z4930,Z481,Z481⟩,⟨(R u28 Z1410 28),(R Z5863 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),(R Z7172 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3351⟩,⟨⟨Z631,Z5233,Z631,Z631⟩,⟨(R u100 Z1741 100),Z6154,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2501,Z3587⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z5563,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1975,(R Z6532 u88 88),Z1975,Z1975⟩,(R Z2849 u63 63)⟩,⟨⟨Z334,Z4853,Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z6887,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R Z517 u27 27),Z4950,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u94 94),Z5956,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2316 u46 46),(R Z7288 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3390⟩,⟨⟨Z680,(R (R Z5291 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1789 u36 36),Z6216,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2560,Z3649⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4250 u63 63) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u91 Z961 91),(R (R Z5585 u63 63) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2013 71),Z6636,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4872 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R (R Z5815 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6909,Z2200,Z2200⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z5020 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1581 96),Z6030,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2388 126),(R Z7585 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩,⟨⟨(R u7 Z720 7),Z5331,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1853 100),(R Z6288 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2620,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z804 96),Z5388,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1898,(R Z6408 u88 88),Z1898,Z1898⟩,(R Z2661 u116 116)⟩,⟨⟨Z291,Z4770,Z291,Z291⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u100 Z2068 100),(R Z6712 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2949 121)⟩,⟨⟨Z456,(R (R Z4897 u63 63) u127 127),Z456,Z456⟩,⟨(R u91 Z1379 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2245,(R Z7116 u116 116),Z2245,Z2245⟩,Z3318⟩,⟨⟨(R Z598 u92 92),Z5202,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1700 65),Z6104,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z7809,Z2463,Z2463⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R Z5417 u63 63) u127 127),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),Z6480,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2743 u54 54)⟩,⟨⟨(R u7 Z311 7),Z4796,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5772,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z6815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z485,Z4934,Z485,Z485⟩,⟨Z1447,(R (R Z5867 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z7203,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3357⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5266,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1749 100),(R Z6162 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2505,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5570,Z917,Z917⟩,⟨(R u7 Z1984 7),Z6588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2858⟩,⟨⟨(R u7 Z338 7),Z4857,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5797,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,Z3071⟩,⟨⟨Z523,Z4974,Z523,Z523⟩,⟨(R u62 Z1509 62),Z5972,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2334,Z7367,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z693,(R Z5299 u117 117),Z693,Z693⟩,⟨(R u100 Z1793 100),Z6236,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2582 u54 54),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4541,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5718,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z6652,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2926 u88 88) u116 116)⟩,⟨⟨(R u1 Z392 1),Z4878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5826,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2208,(R Z6957 u116 116),Z2208,Z2208⟩,(R u126 Z3197 126)⟩,⟨⟨(R u28 Z562 28),Z5036,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z6040,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨Z2401,Z7631,Z2401,Z2401⟩,Z3475⟩,⟨⟨Z758,Z5337,Z758,Z758⟩,⟨(R u100 Z1862 100),(R Z6308 u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2629,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1918 u117 117),Z6428,(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2665⟩,⟨⟨(R Z295 u69 69),Z4777,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1078,Z5754,Z1078,Z1078⟩,⟨(R u100 Z2074 100),(R Z6720 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z470,Z4901,Z470,Z470⟩,⟨(R u91 Z1386 91),Z5854,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2252,Z7144,Z2252,Z2252⟩,Z3322⟩,⟨⟨Z612,(R (R Z5207 u63 63) u127 127),Z612,Z612⟩,⟨Z1706,Z6116,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7851 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z5544,Z883,Z883⟩,⟨Z1956,(R Z6500 u88 88),Z1956,Z1956⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z317 7),Z4817,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5779 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z489,Z4941,Z489,Z489⟩,⟨Z1461,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1461,Z1461⟩,⟨(R u100 Z2285 100),Z7235,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3375⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5275,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u100 Z1753 100),Z6176,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2512 57),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5576 u63 63) u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1992 7),Z6604,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5805,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2185,Z6896,Z2185,Z2185⟩,(R Z3118 u116 116)⟩,⟨⟨Z546,(R (R Z4978 u63 63) u127 127),Z546,Z546⟩,⟨(R u62 Z1520 62),Z6004,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2345,(R Z7395 u116 116),Z2345,Z2345⟩,Z3437⟩,⟨⟨(R Z703 u94 94),(R (R Z5306 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1799 100),(R Z6252 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2605,Z3677⟩⟩,⟨⟨⟨Z247,(R (R Z4645 u63 63) u127 127),Z247,Z247⟩,⟨Z1032,Z5732,Z1032,Z1032⟩,⟨Z2030,(R Z6668 u116 116),Z2030,Z2030⟩,(R (R Z2930 u88 88) u116 116)⟩,⟨⟨(R u65 Z421 65),(R (R Z4882 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1290 28),Z5830,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2224,(R (R Z6990 u88 88) u116 116),Z2224,Z2224⟩,(R u126 Z3202 126)⟩,⟨⟨(R u28 Z566 28),Z5049,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,Z6047,Z1659,Z1659⟩,⟨Z2428,(R Z7683 u116 116),Z2428,Z2428⟩,Z3503⟩,⟨⟨(R Z779 u32 32),Z5370,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6344 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2633,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30755 ok30755)
