import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s29092 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 900814492802809900) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 864785692092792876) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 5534689829625983565832) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007699) (lf 999900282681540634) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 1035933474257109003) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 119852807913524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223433) (lf 8191246156226359771144) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 936849888971980842) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 85765396955164) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 9371864829330008408128) (lf 12819161239) (lf 12819161239)) (node (lf 999920078253867210) (lf 7305766414088694906892) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440955)) (node (node (lf 86322065875085) (lf 918828887084204072) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 1035947767908483156) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 6272586621870053474326) (lf 128108608413863) (lf 128108608413863)) (lf 3473785))) (node (node (node (lf 1335443) (lf 105557411659787) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 9371864818334892130348) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 828744803935240200) (lf 13758980291) (lf 13758980291)) (node (lf 8523800679) (lf 7674638256163890004000) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 112155823800331) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1144037459110920244) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 8560199074089963962416) (lf 3260685) (lf 3260685))) (node (node (lf 10000416900) (lf 864776894657495068) (lf 10000416900) (lf 10000416900)) (node (lf 11585104749883086422042) (lf 9371954901322555981888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 6051225691885624573972) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 1302559) (lf 1035930175722176552) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1117019159478976598) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 7674584207470803320854) (lf 8121032777) (lf 8121032777)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 136348770959412) (lf 13221568645) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 900822184887795764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 6125057697579801018376) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186360) (lf 6494001601647080685604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695879) (lf 139647037456468) (lf 1695879) (lf 1695879)) (node (lf 3288670225) (lf 8043699252721969889338) (lf 3288670225) (lf 3288670225)) (node (lf 6510272585) (lf 6272586616372495335436) (lf 6510272585) (lf 6510272585)) (node (lf 3440925) (lf 7674737351848366751806) (lf 3440925) (lf 3440925))) (node (node (lf 270345) (lf 864776895999770652) (lf 270345) (lf 270345)) (node (lf 12953559197) (lf 1035937872303800392) (lf 12953559197) (lf 12953559197)) (node (lf 6510338081) (lf 6125057704176870785044) (lf 6510338081) (lf 6510338081)) (lf 3375445)) (node (node (lf 12819095707) (lf 5772050472) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 101164466003980) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315497005) (lf 999900282413105174) (lf 7315497005) (lf 7315497005)) (lf 1008892084880637963))) (node (node (node (lf 1122313) (lf 1144016568389681163) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 918844280247222324) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902529086) (lf 7305703377987562766374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 1008926172627337306) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 6125057699778824273932) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 981870486714220572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1008918473160179788) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214430625952) (lf 1044936278552674324) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359079)) (node (node (lf 123705863938193) (lf 1144050653250650152) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028807) (lf 101166881923120) (lf 7047028807) (lf 7047028807)) (node (lf 7449944113) (lf 7010483408616565243930) (lf 7449944113) (lf 7449944113)) (lf 5637472267)))) (node (node (node (node (lf 1106053) (lf 94563771711499) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 6124985639985762959368) (lf 128107132035209) (lf 128107132035209)) (node (lf 111830139851395718072385586) (lf 7674755346455666966554) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 1144019866924613643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 139646433132596) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 8560289124092278980616) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 7674737340853250474026) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1008892084880736284) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270054) (lf 1035933474257272896) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305051) (lf 7453376395475658784780) (lf 15101305051) (lf 15101305051)) (lf 3162431)) (node (node (lf 88521223348365) (lf 1008900880973791272) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 1117015860944044116) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 7453178242589612261398) (lf 135805189808295) (lf 135805189808295)) (lf 3375485))) (node (node (node (lf 1089541) (lf 109960491499572) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1035922479140995116) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 8191029983444245594120) (lf 14698504387) (lf 14698504387)) (node (lf 16712130791) (lf 909828290536620064) (lf 16712130791) (lf 16712130791))) (node (node (lf 385035) (lf 1035940071326973963) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 864793388674187322) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8781316788803793485836) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 999903583229689918) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 981870486713958428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 8043699260418551283784) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 7305604288900155785236) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 6375612447) (lf 105558888153128) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 9150593986731289870426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757367775272) (lf 6494019608349008805910) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 774704906874748956))) (node (node (node (lf 11074183301) (lf 900822189115768890) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 981886979388424244) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 7305649318299359805448) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040507) (lf 8560036937906308562980) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574581133446) (lf 123154362794070) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 102260353433658) (lf 105564995961004) (lf 105564995961004)) (node (lf 712777) (lf 7305604284502109274124) (lf 712777) (lf 712777)) (node (lf 3178785) (lf 8560226106682844512324) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 9150449837458353291292) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 9150566955237920948296) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212113) (lf 6494001592850987663380) (lf 123710025212113) (lf 123710025212113)) (lf 3539285)) (node (node (lf 14966841503) (lf 136347495596072) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 909809595953266710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718439) (lf 7674737329858134196246) (lf 17114718439) (lf 17114718439)) (lf 1116978477548142603))) (node (node (node (lf 900799099506311300) (lf 105558753935367) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 1008916274136809524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 8781442887394336833544) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388959) (lf 882806693175001126) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456905) (lf 1144034160575987723) (lf 11879456905) (lf 11879456905)) (node (lf 12819308723) (lf 9372062984415078187066) (lf 12819308723) (lf 12819308723)) (node (lf 12765696389844702937114) (lf 7674593209172499939340) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440941)) (node (node (lf 18143888236557) (lf 1144000075715477532) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9150566957436944203852) (lf 17114325167) (lf 17114325167)) (node (lf 1900740) (lf 7453376399873705295892) (lf 1900740) (lf 1900740)) (lf 3408241)) (node (node (lf 1008894837821505680) (lf 94563637559340) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 1044931878425788464) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047094321) (lf 7453223280784909303834) (lf 7047094321) (lf 7047094321)) (lf 123151745089547)))) (node (node (node (node (lf 1597573) (lf 1035922481355735084) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 8043681230626878980140) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044945627757707400) (lf 7305577260705321746440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16510501042) (lf 6125057710773940551712) (lf 16510501042) (lf 16510501042))) (node (node (lf 112711552868493) (lf 109956934729739) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 136347495612468) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 6051198665889813790732) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 999900284157935664) (lf 3383707) (lf 3383707))) (node (node (lf 3557007381) (lf 7084324429206577840156) (lf 3557007381) (lf 3557007381)) (node (lf 1107989973884518550) (lf 1008911876090413120) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101304989) (lf 8781559983183671934988) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 103914386137229) (lf 5771788328) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602263833815416992) (lf 1144050653250650196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108013067185733798) (lf 828750302432985110) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 5771788299) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1035922479141011500) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 6051252706886319079432) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023655) (lf 7674728328156437577760) (lf 2023655) (lf 2023655))) (node (node (lf 1302673) (lf 9060401236) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 7527172404258653405242) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 828744804203675660) (lf 6376054855) (lf 6376054855)) (node (lf 3326223) (lf 1044942878038360132) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 1144000075715215388) (lf 1543675913) (lf 1543675913)) (node (lf 855787295844221082) (lf 109956934828104) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479630) (lf 6125039689778361270292) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375437)) (node (node (lf 4228112407) (lf 109956800512040) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 9372063005305799114848) (lf 13490495683) (lf 13490495683)) (node (lf 16712016073) (lf 7453277321781414592534) (lf 16712016073) (lf 16712016073)) (lf 837755296490422283))) (node (node (node (lf 73735) (lf 102260219002891) (lf 73735) (lf 73735)) (node (lf 12550791339) (lf 900825483422728244) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 828753600028393480) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 208915397509228) (lf 7305703376888051138596) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3288473613) (lf 136347495612423) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 1116994970223018042) (lf 105564995944592) (lf 105564995944592)) (node (lf 794709) (lf 8559982881516640485388) (lf 794709) (lf 794709)) (lf 3162407)) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 9372062992111659581512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345490593) (lf 7010555462912068419604) (lf 141302345490593) (lf 141302345490593)) (lf 3490139)) (node (node (lf 6509830173) (lf 126450683002920) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177416278150) (lf 909811795379175450) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718383) (lf 8191291199919214952470) (lf 17114718383) (lf 17114718383)) (lf 3489988619))) (node (node (node (lf 1138699) (lf 105562176667712) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 112155823800372) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 999900281473581064) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118846) (lf 999900283486847014) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14027202705) (lf 1117015861950873696) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 8043681241621995257920) (lf 12819308695) (lf 12819308695)) (node (lf 122610379350171) (lf 7305676342096147333132) (lf 122610379350171) (lf 122610379350171)) (lf 3375413)) (node (node (lf 1279039888305635348) (lf 1116978477548617756) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 9371954907919625748556) (lf 35738356162593) (lf 35738356162593)) (node (lf 15570862244) (lf 7674755343157132083220) (lf 15570862244) (lf 15570862244)) (lf 3506545)) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 1044949471014486096) (lf 7047094345) (lf 7047094345)) (node (lf 1657385142991847472) (lf 828755800259641370) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 139647037456424)))) (node (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 918828887621337132) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 5903633718300100444168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 828753601639006240) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 1117002667811340360) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 1117012562409111604) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 828743704692031500) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 8560145030894435418160) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122309) (lf 8043555121041219354652) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 8265123235300205346880) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 828744804740546580) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 8117414157133615939732) (lf 139646432870440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 1144034160575987798) (lf 13356277955) (lf 13356277955)) (node (lf 7047274569) (lf 8191075027137100775446) (lf 7047274569) (lf 7047274569)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 123154631229492) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 8486484153190006341676) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124497688531386380) (lf 7305631303900850290696) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303956299961) (lf 8191291205416773091360) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1433739) (lf 123154631229524) (lf 1433739) (lf 1433739)) (node (lf 3288703017) (lf 9150485882748046737466) (lf 3288703017) (lf 3288703017)) (node (lf 6510272597) (lf 8559964867118130970636) (lf 6510272597) (lf 6510272597)) (node (lf 3277083) (lf 1044943977549987910) (lf 3277083) (lf 3277083))) (node (node (lf 188425) (lf 8043618171436002656284) (lf 188425) (lf 188425)) (node (lf 12953559227) (lf 1117002666804412488) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621381278) (lf 7453205263087864905748) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3178833)) (node (node (lf 10805829783) (lf 981896874993221672) (lf 10805829783) (lf 10805829783)) (node (lf 13490495621) (lf 891787500862357512) (lf 13490495621) (lf 13490495621)) (node (lf 1949866) (lf 8781442895090918227990) (lf 1949866) (lf 1949866)) (lf 85771235786780))) (node (node (node (lf 1122439) (lf 1035930175722176523) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 981890277923356724) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 6494019600652427411464) (lf 6376005711) (lf 6376005711)) (node (lf 17181671612) (lf 7674737337554715590692) (lf 17181671612) (lf 17181671612))) (node (node (lf 5435957257) (lf 139646433148939) (lf 5435957257) (lf 5435957257)) (node (lf 1532083) (lf 1035930175722405946) (lf 1532083) (lf 1532083)) (node (lf 8120967241) (lf 828750301761896460) (lf 8120967241) (lf 8120967241)) (lf 3408169)) (node (node (lf 120409073868947) (lf 918820091662532636) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 1035940071327039564) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 855785094202769428) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408225)) (node (node (lf 106113677910173) (lf 1035947767908483112) (lf 106113677910173) (lf 106113677910173)) (node (lf 4899528773) (lf 792723702222815268) (lf 4899528773) (lf 4899528773)) (node (lf 7449976937) (lf 8781695096670051434518) (lf 7449976937) (lf 7449976937)) (lf 105557411561483))) (node (node (node (lf 614411) (lf 981890281211904064) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 1035940071326974004) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (node (lf 17249067257) (lf 7674737338654227218470) (lf 17249067257) (lf 17249067257))) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 918839882737614912) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066955) (lf 7453277316283856453644) (lf 122610245066955) (lf 122610245066955)) (lf 3506485)) (node (node (lf 88521223397525) (lf 9150593952646429409308) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 126450683002964) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 8781587009179482718228) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 3422904355) (lf 837764094328520748) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147973) (lf 6272523563778688778248) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007735) (lf 7453277323980437848090) (lf 1007735) (lf 1007735)) (lf 837764097751072812))))) (node (node (node (node (node (lf 548871) (lf 918828887084204043) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 864785692227010604) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 5682263782215928414216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007667) (lf 7453340374375221149722) (lf 1007667) (lf 1007667))) (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 123151745450036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436416017) (lf 8560181037701221892104) (lf 5436416017) (lf 5436416017)) (node (lf 17248821441) (lf 999900283755282474) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 864776894657396764) (lf 12013723795) (lf 12013723795)) (node (lf 16577454231) (lf 105558888316992) (lf 16577454231) (lf 16577454231)) (node (lf 999920078253867162) (lf 7453340366678639755276) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473723)) (node (node (lf 103914386186389) (lf 94563637493800) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 1117012562409111636) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 6493947550754970746902) (lf 135805726941383) (lf 135805726941383)) (lf 3539321))) (node (node (node (lf 1597587) (lf 105562444922932) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 94563772039212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 7231799291609604079624) (lf 14698520779) (lf 14698520779)) (node (lf 8523800663) (lf 8560081971703559094304) (lf 8523800663) (lf 8523800663))) (node (node (lf 139275) (lf 112155958018059) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1144040757645852724) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 8560226095687728234544) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 900805692213329948) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 9372062987713613070400) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 6125012668180596998164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975)) (node (node (lf 2214846491) (lf 1116994970222805032) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1144040757645852758) (lf 14161633475) (lf 14161633475)) (node (lf 8121032745) (lf 828753600967917590) (lf 8121032745) (lf 8121032745)) (lf 105562176487435))) (node (node (node (lf 10000375941) (lf 139646432870411) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664867) (lf 918836583665713204) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849541) (lf 6272631650169745866760) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200477880) (lf 828753601907441700) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1433759) (lf 139646433132555) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 8265060181606887161914) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 6493947545257412608012) (lf 8120967255) (lf 8120967255)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 864776896133988380) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1117002666804428872) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 6493992585651732906004) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 14966579355) (lf 119852807913512) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 792714906532446228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 1044936278686892054) (lf 1957999) (lf 1957999)) (lf 1035913683047514123))) (node (node (node (lf 4899282953) (lf 900825487650652224) (lf 4899282953) (lf 4899282953)) (node (lf 59926672416805) (lf 109956800512052) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 7674638242969750470664) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902398014) (lf 7674638259462424887334) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 9371927876426256826426) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 7674584201973245181964) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 8043618172539877081226) (lf 1008892084881096732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1035940071327055948) (lf 12819325087) (lf 12819325087)) (node (lf 6913024067) (lf 7305793440084505690132) (lf 6913024067) (lf 6913024067)) (lf 3342697)) (node (node (lf 123708011454621) (lf 864785690750517292) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528713) (lf 891809491094913072) (lf 4899528713) (lf 4899528713)) (node (lf 7449747505) (lf 7305631313796454940698) (lf 7449747505) (lf 7449747505)) (lf 9060401192)))) (node (node (node (node (lf 1138821) (lf 981879282806915083) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 7527172396562072010796) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747652) (lf 6493920521460625080328) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023635) (lf 8191264180520473935898) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 109960223162440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 119852807929908) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 5534689831825006821388) (lf 123709085573321) (lf 123709085573321)) (node (lf 3350935) (lf 882806693846089776) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1035913683047612444) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 1116998268757901376) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832853197) (lf 8191246158425383026700) (lf 14832853197) (lf 14832853197)) (lf 3309887)) (node (node (lf 103914654638229) (lf 1116987273641295912) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545776) (lf 1144037459110920276) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365787996358) (lf 8559982887014198624278) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391869))) (node (node (node (lf 872488965) (lf 112155286732811) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1116987273641623596) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 8559964864919107715080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040055) (lf 936849888300892192) (lf 2040055) (lf 2040055))) (node (node (lf 81605370723245044590002182) (lf 1117004866834595916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 864793388808405050) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 6051207673089068548108) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244303) (lf 891820490707484740) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 1008892084880834588) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 8265060189303468556360) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 7453178241490100633620) (lf 140202833862863) (lf 140202833862863)) (lf 3162443)) (node (node (lf 2080595991) (lf 981890277923356712) (lf 2080595991) (lf 2080595991)) (node (lf 11953832472922519257092) (lf 9371954915616207143002) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016103) (lf 7674611229068567592982) (lf 16712016103) (lf 16712016103)) (lf 774704900767711243))) (node (node (node (lf 13221666949) (lf 900822184887795723) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 1008908577555300404) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989769924) (lf 7674584199774221926408) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1007707) (lf 828755800930730020) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 123151745466379) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 981886979388637242) (lf 97318457409680) (lf 97318457409680)) (node (lf 991319) (lf 7453178237092054122508) (lf 991319) (lf 991319)) (node (lf 3195173) (lf 8191291226307494019142) (lf 3195173) (lf 3195173))) (node (node (lf 102815008792731) (lf 7527172387765978988572) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244511) (lf 9371927884122838220872) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212065) (lf 828753600833699860) (lf 123710025212065) (lf 123710025212065)) (lf 3359067)) (node (node (lf 1318945) (lf 139646433132584) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 765696606900404250) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911055) (lf 8191246163922941165590) (lf 16040911055) (lf 16040911055)) (lf 1144000075715018763))) (node (node (node (lf 900799099506311300) (lf 105562176651328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 1035937872303685684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 882806691161735176) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388927) (lf 891813892429758502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14026940553) (lf 1035951068658057312) (lf 14026940553) (lf 14026940553)) (node (lf 12416606375) (lf 7527172407557188288576) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388194831515674) (lf 8560036924712169029644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457325)) (node (node (lf 15944730714125) (lf 981870486714236956) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 9371927886321861476428) (lf 17114325151) (lf 17114325151)) (node (lf 1900708) (lf 7674737328758622568468) (lf 1900708) (lf 1900708)) (lf 3441009)) (node (node (lf 1008911880453079196) (lf 94563771777068) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7047028805) (lf 1071953476190060592) (lf 7047028805) (lf 7047028805)) (node (lf 1657385143260479568) (lf 828753601236353050) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 126450682626059)))) (node (node (node (node (lf 1138823) (lf 1035922479140667403) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 8265042159511796252716) (lf 11611185315) (lf 11611185315)) (node (lf 1044949476249747592) (lf 7674512142180183867400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 991349) (lf 6493992592248802672672) (lf 991349) (lf 991349))) (node (node (lf 95118293049477) (lf 109960491614280) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 139646433148980) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 6124985642184786214924) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 1044936280431722544) (lf 3178761) (lf 3178761))) (node (node (lf 5704491029) (lf 7379472334386467536924) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 1035933474257289280) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 5903633724897170210836) (lf 14832738461) (lf 14832738461)) (lf 3440961)) (node (node (lf 121506572181645) (lf 119852807651368) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1008926169741606998) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 7010483406417541988374) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 119852807651339) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1116987273641639980) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 6125039683181291503624) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 8191237162221244547104) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 5772050443) (lf 1433745) (lf 1433745)) (node (lf 3288719401) (lf 900822185693216826) (lf 3288719401) (lf 3288719401)) (node (lf 6376054807) (lf 7010438364923710062604) (lf 6376054807) (lf 6376054807)) (node (lf 3227927) (lf 1071964475802632260) (lf 3227927) (lf 3227927))) (node (node (lf 188437) (lf 7527109337371195686940) (lf 188437) (lf 188437)) (node (lf 855787295844155546) (lf 981894675970031688) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1008928926708908190) (lf 6493974571253223391252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391821)) (node (node (lf 6375596055) (lf 109956934729768) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 9372063008604333998182) (lf 13758931139) (lf 13758931139)) (node (lf 136355080093896) (lf 7674638250666331865110) (lf 136355080093896) (lf 136355080093896)) (lf 864776894657298443))) (node (node (node (lf 188423) (lf 102260353220619) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 918839882200645684) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989720716) (lf 7305658325498614562824) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105565) (lf 7674638258362913259556) (lf 2105565) (lf 2105565))) (node (node (lf 5435957261) (lf 136348502523990) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1144016568389894202) (lf 1466419) (lf 1466419)) (node (lf 8120868937) (lf 8781343810401557757964) (lf 8120868937) (lf 8120868937)) (lf 3211559)) (node (node (lf 120409073885339) (lf 9150485866255372320796) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719070832476190) (lf 112155958083660) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709890896033) (lf 7674638249566820237332) (lf 123709890896033) (lf 123709890896033)) (lf 3539291)) (node (node (lf 53330676293661) (lf 136347495612456) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 936833392740794394) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 8560226081394077073430) (lf 140203773452495) (lf 140203773452495)) (lf 9328558120))) (node (node (node (lf 106507) (lf 105558888153099) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 112155958018100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 7305766411889671651336) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708849987774) (lf 1044936279760633894) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7674638256168252833928) (lf 1117015860944044043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577454265) (lf 8265042170506912530496) (lf 16577454265) (lf 16577454265)) (node (lf 121510733439179) (lf 7453250294686092181516) (lf 121510733439179) (lf 121510733439179)) (lf 3391797)) (node (node (lf 1279039888305635340) (lf 1144000075715493916) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 9372062994310682837068) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 8560199058696801173524) (lf 1892455) (lf 1892455)) (lf 3539313)) (node (node (lf 2617548835) (lf 1144008871808237612) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 5460866824533992112136) (lf 5436416009) (lf 5436416009)) (node (lf 1657384043480219696) (lf 7010528444612839030810) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 139646432772107)))) (node (node (node (node (lf 1204363) (lf 1144008871808172043) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 918828887755554860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 6051207670890045292552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523817079) (lf 7674593220167616217120) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1144034160575987764) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 7010429357724455305228) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178765) (lf 7674728336952530599984) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 8264916049926136627228) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909034) (lf 9150566950839874437184) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 7305586274501646270484) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 864793387331960872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1035951066443415638) (lf 13624713411) (lf 13624713411)) (node (lf 7047274537) (lf 8560009908611962896406) (lf 7047274537) (lf 7047274537)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 126450682724363) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 9150566939844758159404) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124496039062568972) (lf 7674566185375712411656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905775456441) (lf 8560226086891635212320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695883) (lf 126450682986507) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 9371846811632964010042) (lf 4362477613) (lf 4362477613)) (node (lf 5839167561) (lf 8781325796003048243212) (lf 5839167561) (lf 5839167561)) (node (lf 3326235) (lf 1044946176573243466) (lf 3326235) (lf 3326235))) (node (node (lf 2214764553) (lf 9150422815860589019164) (lf 2214764553) (lf 2214764553)) (node (lf 12685107373) (lf 1144024264971288648) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530023070) (lf 7674566191972782178324) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211601)) (node (node (lf 12819112095) (lf 1008918473160097832) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 936823497538797576) (lf 13758931077) (lf 13758931077)) (node (lf 1654954) (lf 891813891356016662) (lf 1654954) (lf 1654954)) (lf 85767678558219))) (node (node (node (lf 1237127) (lf 1116994971229945914) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1008911876090232884) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7674611221371986198536) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 139647305891926) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1116994970223034426) (lf 1466531) (lf 1466531)) (node (lf 794697) (lf 7305631306099873546252) (lf 794697) (lf 794697)) (lf 3457321)) (node (node (lf 6862900449933387776138) (lf 8043699236229295472668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 1117004865827668044) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 891813891221798932) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490145)) (node (node (lf 123705863954589) (lf 1117012562409111592) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 792723702625468452) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976913) (lf 6051252716781923729434) (lf 7449976913) (lf 7449976913)) (lf 109960223064104))) (node (node (node (lf 1155211) (lf 1008911878707740736) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 8191237149027105013768) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 8560226090190170095654) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 918839882871832640) (lf 12819259559) (lf 12819259559)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 136347495612500) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 8560289130689348747284) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249)) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 6493884492663606050824) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 7674638252865355120666) (lf 974947) (lf 974947)) (lf 837764092583575563))))) (node (node (node (node (node (lf 548899) (lf 94563637493771) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8043645201829859950636) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 5903624711100845686792) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 7674701303260138422298) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 1116998268757737483) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 126450682986548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 8191291192222633558024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1157564758855778496) (lf 1044936280029069354) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14161207443) (lf 85767544438812) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 981890277923520576) (lf 16577257623) (lf 16577257623)) (node (lf 999920078253801626) (lf 8191210129628363997196) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506491)) (node (node (lf 103914386186381) (lf 94563771711528) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 1144034160575987796) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 828747003898052630) (lf 135805726941351) (lf 135805726941351)) (lf 3187075))) (node (node (node (lf 1597603) (lf 109960223064116) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 981879282807242796) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 7305586267904576503816) (lf 13893198019) (lf 13893198019)) (node (lf 7986798679) (lf 8781442900588476366880) (lf 7986798679) (lf 7986798679))) (node (node (lf 90119) (lf 981896874993221643) (lf 90119) (lf 90119)) (node (lf 12819226795) (lf 1144050653250650164) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 8560289146082511536176) (lf 3326221) (lf 3326221))) (node (node (lf 10470203524) (lf 918820090991247388) (lf 10470203524) (lf 10470203524)) (node (lf 105016045559963) (lf 918844280784126024) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195727) (lf 6272586620770541846548) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 2214846487) (lf 1144016568389681192) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1144050653250650198) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 7674593214670058078230) (lf 7047028777) (lf 7047028777)) (lf 126452897726475))) (node (node (node (lf 11074117765) (lf 139647305891892) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 102260219002932) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708339384) (lf 7305658340891777351716) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1695903) (lf 119852807929867) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 9150503897146556252218) (lf 106114751766673) (lf 106114751766673)) (node (lf 794711) (lf 828747003226963980) (lf 794711) (lf 794711)) (node (lf 3490077) (lf 8191246189211708604484) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 8043645193033766928412) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 1144024264971305032) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510223393) (lf 828752501322055700) (lf 6510223393) (lf 6510223393)) (lf 3424597)) (node (node (lf 12819095703) (lf 123151745450024) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 909808496441638932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 8560145016600784257046) (lf 8523735143) (lf 8523735143)) (lf 1116978477548142599))) (node (node (node (lf 79791760605864921497911300) (lf 900825487919087680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416781) (lf 109956934729780) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448523) (lf 8191147077034557440008) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544365527102) (lf 8560081975002093977638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940557) (lf 1117012562409111563) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 9150593969139103825978) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002698) (lf 8560027917512914272268) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3375405)) (node (node (lf 1286173) (lf 1035913683047972892) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 1117004865827684428) (lf 17114325179) (lf 17114325179)) (node (lf 6913024035) (lf 7453367392674450538516) (lf 6913024035) (lf 6913024035)) (lf 3285391)) (node (node (lf 123708011454609) (lf 900814488306352172) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 936845487368699952) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726385) (lf 7453205266386399789082) (lf 7315726385) (lf 7315726385)) (lf 5771689995)))) (node (node (node (node (lf 1204357) (lf 1008900883591462956) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 900814489111822380) (lf 29139809902597) (lf 29139809902597)) (node (lf 936859236700815496) (lf 828743704423596040) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 8560226083593100328986) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 109956934729735) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 123151745466420) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 5682263784414951669772) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 891813893100847152) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465171) (lf 1116978477548240924) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 1144019866924777536) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853149) (lf 8781541968785162420236) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 103914654638221) (lf 105557411659816) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 1117019159478976596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365787996326) (lf 6125039690877872898070) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 9060384820) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1144008871808499756) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 6272586614173472079880) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 1044936279357980704) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187979) (lf 1117004865827602443) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 8043645209526441345082) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 6272568601973985820684) (lf 5704818709) (lf 5704818709)) (node (lf 3260687) (lf 936856486981271620) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1035913683047710748) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 9150503904843137646664) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862815) (lf 8559982885914686996500) (lf 140202833862815) (lf 140202833862815)) (lf 3195211)) (node (node (lf 4228112411) (lf 1008911876090232872) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 9372063002007264231514) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257865) (lf 8560054944608236683286) (lf 15638257865) (lf 15638257865)) (lf 85770967089180))) (node (node (node (lf 13221798021) (lf 918836583665713163) (lf 13221798021) (lf 13221798021)) (node (lf 12550774955) (lf 1116994970222805044) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 8560027915313891016712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007675) (lf 7674611236765148987428) (lf 1007675) (lf 1007675))) (node (node (lf 1140957193) (lf 126450683002891) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 1008908577555513402) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510256201) (lf 7674539165976971395084) (lf 6510256201) (lf 6510256201)) (node (lf 3227941) (lf 8560226107782356140102) (lf 3227941) (lf 3227941))) (node (node (lf 120407194837147) (lf 900805693018800156) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 9150593976835685220424) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490641) (lf 7674593213570546450452) (lf 141302345490641) (lf 141302345490641)) (lf 3391835)) (node (node (lf 6509830175) (lf 119852807929896) (lf 6509830175) (lf 6509830175)) (node (lf 8486430125394151096454) (lf 765696607303057434) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 8560181045397803286550) (lf 16040911023) (lf 16040911023)) (lf 94567060045864))) (node (node (node (lf 109960357789828) (lf 105558753935371) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421184014633310388236) (lf 1117002666804314164) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893198023) (lf 891813890416492552) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 909828290939273254) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 1035951066443415563) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 900825484228100160) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825607806998102042) (lf 828755799320117260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506477)) (node (node (lf 18143888187405) (lf 1008892084881113116) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588751483038) (lf 8486511192379956658252) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15570862244) (lf 8191246162823429537812) (lf 15570862244) (lf 15570862244)) (lf 3457393)) (node (node (lf 1008911880453079184) (lf 981879282806980652) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899512329) (lf 114361558327376) (lf 4899512329) (lf 4899512329)) (node (lf 1657385143260479536) (lf 7453232287984164061210) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 136348502523944)))) (node (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 9150485875051465343020) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249731208) (lf 8191020976244990836744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 958549) (lf 7674584212968361459744) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 1008916276754251848) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1008926169741606964) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 6272559594774731063308) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 7231979457584931782704) (lf 3211529) (lf 3211529))) (node (node (lf 5704687637) (lf 7527046286976412385308) (lf 5704687637) (lf 5704687637)) (node (lf 16644571321) (lf 1116998268757917760) (lf 16644571321) (lf 16644571321)) (node (lf 1008927827197264028) (lf 6124994653782087483412) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3473729)) (node (node (lf 6936696433977169445004) (lf 123151745187880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 1035947767908483158) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 7305631311597431685142) (lf 1908841) (lf 1908841)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 119856096297012) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1144008871808516140) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 6493974564656153624584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583272) (lf 7674737335355692335136) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 119852807913483) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 900822185827434554) (lf 4362477615) (lf 4362477615)) (node (lf 5839052823) (lf 7453160222693544607756) (lf 5839052823) (lf 5839052823)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 2214780937) (lf 837755298235498524) (lf 2214780937) (lf 2214780937)) (node (lf 846779546229620890) (lf 1008916274136907848) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479582) (lf 828750302298767380) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3457357)) (node (node (lf 6375858207) (lf 1117002666804314152) (lf 6375858207) (lf 6375858207)) (node (lf 13758963909) (lf 792708309060026376) (lf 13758963909) (lf 13758963909)) (node (lf 16040681643) (lf 8191147084731138834454) (lf 16040681643) (lf 16040681643)) (lf 85770967351324))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 105558753935412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (node (lf 2105533) (lf 8560081973902582349860) (lf 2105533) (lf 2105533))) (node (node (lf 2214731785) (lf 136347495612427) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 981886979388653626) (lf 3959857203) (lf 3959857203)) (node (lf 696393) (lf 6051252709085342334988) (lf 696393) (lf 696393)) (lf 3309863)) (node (node (lf 120407194820755) (lf 9371846795140289593372) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575611) (lf 981896874993287244) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 8560081965106489327636) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 6510092321) (lf 139646433148968) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 792721503602212896) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8781587010278994346006) (lf 140203773452463) (lf 140203773452463)) (lf 102258474024971))) (node (node (node (lf 221195) (lf 105562445103168) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 981896874993221684) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7674701293364533772296) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708313116862) (lf 1071957877524906022) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1204243) (lf 1144037459715145824) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 9150485886046581620800) (lf 12416508055) (lf 12416508055)) (node (lf 121510733439131) (lf 8191120057635816423436) (lf 121510733439131) (lf 121510733439131)) (lf 3424565)) (node (node (lf 1279038238836817932) (lf 8265123215508996046876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 119852807929940) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 8191291198819703324692) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 2885984291) (lf 7379535393577343860780) (lf 2885984291) (lf 2885984291)) (node (lf 7047028745) (lf 6051162634893771505672) (lf 7047028745) (lf 7047028745)) (node (lf 958547) (lf 7453250302382673575962) (lf 958547) (lf 958547)) (lf 94567060111404)))) (node (node (node (node (lf 1335435) (lf 102258474123275) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 8043699245025388494892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 6124994647185017716744) (lf 13893214411) (lf 13893214411)) (node (lf 8121147495) (lf 8560036935707285307424) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 1144024265575612488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1035951066443415604) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 7231790286609372577804) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 9150359765465805717532) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 8486511185782886891584) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 7674521155976508391444) (lf 69825498701911) (lf 69825498701911)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 102260219002920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1117015860944044118) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 6272631657866327261206) (lf 66527500754985) (lf 66527500754985)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 136348502523956) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 8191075019440519381000) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303956185273) (lf 8781587015776552484896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302663) (lf 136348502523988) (lf 1302663) (lf 1302663)) (node (lf 3288702993) (lf 918836584202731578) (lf 3288702993) (lf 3288702993)) (node (lf 8120885333) (lf 6051225687487578062860) (lf 8120885333) (lf 8120885333)) (node (lf 3375389) (lf 999913478834339920) (lf 3375389) (lf 3375389))) (node (node (lf 270357) (lf 9371783744745506291740) (lf 270357) (lf 270357)) (node (lf 12685107357) (lf 981894675970048072) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 8191075026037589147668) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 14966595743) (lf 1117004865827602472) (lf 14966595743) (lf 14966595743)) (node (lf 918844288368394372) (lf 792710508083281932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893005) (lf 909828289865531414) (lf 893005) (lf 893005)) (lf 981870486713761803))) (node (node (node (lf 1368199) (lf 1116994970222805003) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 828759097586614280) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 1008926169741606919) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1144016568389910586) (lf 1466515) (lf 1466515)) (node (lf 991329) (lf 7453205258689818394636) (lf 991329) (lf 991329)) (lf 3522857)) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 1144026463994544204) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746397716005126304) (lf 936849887495585812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3514795)) (node (node (lf 123708011454623) (lf 1117015860944044072) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416071) (lf 101166076616740) (lf 5436416071) (lf 5436416071)) (node (lf 7449976881) (lf 6272613645666841002010) (lf 7449976881) (lf 7449976881)) (lf 112155286634507))) (node (node (node (lf 1269899) (lf 1008911876090232843) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 1144026463994478644) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 8560172030501967134728) (lf 5436448841) (lf 5436448841)) (node (lf 17249067201) (lf 8781587019075087368230) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013707411) (lf 1144050653250650123) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 8265060184905422045248) (lf 12819259543) (lf 12819259543)) (node (lf 122610245001371) (lf 909828289194442764) (lf 122610245001371) (lf 122610245001371)) (lf 3359035)) (node (node (lf 103914654638235) (lf 9372062967922403770396) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 139646433149012) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 8781695095570539806740) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 7453115184498247565320) (lf 128107132035271) (lf 128107132035271)) (node (lf 974931) (lf 909828290133966874) (lf 974931) (lf 974931)) (lf 864785690750451723))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94567060389932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 8265006130714777223212) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 128106595131529) (lf 6051198663690790535176) (lf 128106595131529) (lf 128106595131529)) (node (lf 679987) (lf 7453376403172240179226) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 1144019867529101376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 136347495596084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858317001) (lf 8560226073697495678984) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 7674728333653995716650) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 981870486713860124) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 1008911876090396736) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 990912328639266970) (lf 8560145011103226118156) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522875)) (node (node (lf 121506572230797) (lf 981879282806915112) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 1035951066443415636) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 7010456384819777716246) (lf 131407143297191) (lf 131407143297191)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 109955995041803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1008900880974118956) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 7674521149379438624776) (lf 14698537163) (lf 14698537163)) (node (lf 17114800375) (lf 891813892027105312) (lf 17114800375) (lf 17114800375))) (node (node (lf 253963) (lf 1008918473160097803) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 7379562422871689527354) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8559955859918876213260) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 909831590682116158) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 85767544537116) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 918844280918343752) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862875) (lf 828747003763834900) (lf 140202833862875) (lf 140202833862875)) (lf 3293511)) (node (node (lf 4228128799) (lf 105558753935400) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8486511200076538052698) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 8191102048734865047574) (lf 66527500509225) (lf 66527500509225)) (lf 85764591550475))) (node (node (node (lf 13221601413) (lf 864793387331960843) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 102260353220660) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 828752500516749320) (lf 121510062301381) (lf 121510062301381)) (node (lf 140754200363192) (lf 7674593222366639472676) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1695919) (lf 119856096297046) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 9371864826031473524794) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120885321) (lf 7010456379322219577356) (lf 8120885321) (lf 8120885321)) (node (lf 3522845) (lf 8191291225207982391364) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 8265006121918684200988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7674584206371291693076) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490133)) (node (node (lf 14966579351) (lf 126450682986536) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 936830094608564244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 7305793441184017317910) (lf 7449927727) (lf 7449927727)) (lf 1116978478555529244))) (node (node (node (lf 79174032212100) (lf 918839882200645643) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403915789) (lf 981894675969933364) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 8560081958509419560968) (lf 14027448519) (lf 14027448519)) (node (lf 141304358887647) (lf 855785095410728998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 9371954898024021098554) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 828753600296828940) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391789)) (node (node (lf 18143888236565) (lf 1116978477548601372) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 1144026463994560588) (lf 140200551866527) (lf 140200551866527)) (node (lf 15637979301) (lf 7674728321559367811092) (lf 15637979301) (lf 15637979301)) (lf 3375473)) (node (node (lf 864779649745649808) (lf 918828887084269612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436416069) (lf 936845487771353136) (lf 5436416069) (lf 5436416069)) (node (lf 7315529777) (lf 8560009910810986151962) (lf 7315529777) (lf 7315529777)) (lf 123154362794024)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 900814489246040108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 7231790284410349322248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1728691) (lf 8781587012478017601562) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 109960223178824) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 126450683002932) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 5903624713299868942348) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 909828291610361904) (lf 3482023) (lf 3482023))) (node (node (lf 46732801122323) (lf 774704901304713244) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287171734) (lf 981890277923536960) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101305037) (lf 8191264172823892541452) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 121506840682637) (lf 5637570600) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595480224) (lf 1144040757645852756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071984270166769830) (lf 6493974572352735019030) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 5637570571) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 981879282807259180) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 7453178234893030866952) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089207) (lf 7305793446681575456800) (lf 2089207) (lf 2089207))) (node (node (lf 1187975) (lf 1144026463994478603) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 6493929530858903093260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293455) (lf 999906881764573252) (lf 3293455) (lf 3293455))) (node (node (lf 2214780949) (lf 1116978477548339228) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844221098) (lf 9371864833728054919240) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202699612319) (lf 6051252713483388846100) (lf 140202699612319) (lf 140202699612319)) (lf 3342667)) (node (node (lf 6375596059) (lf 1116998268757737512) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918762827780) (lf 9150621011627589025888) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 136904835915977) (lf 7305703369191469744150) (lf 136904835915977) (lf 136904835915977)) (lf 85765396856843))) (node (node (node (lf 1105927) (lf 102263641767994) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1144016568389681204) (lf 11745452195) (lf 11745452195)) (node (lf 990906280989769868) (lf 6494001586253917896712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1007725) (lf 828759099465662500) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 126453166162006) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 1035930175722389562) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120967253) (lf 8191048000041778364428) (lf 8120967253) (lf 8120967253)) (node (lf 3309861) (lf 8781695123058330501190) (lf 3309861) (lf 3309861))) (node (node (lf 102814874558611) (lf 900805693153017884) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956079) (lf 9371954905720602493000) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025113761) (lf 8560036929110215540756) (lf 123710025113761) (lf 123710025113761)) (lf 3473755)) (node (node (lf 4362346525) (lf 123151745466408) (lf 4362346525) (lf 4362346525)) (node (lf 1035937878814244998) (lf 909811794976522266) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718415) (lf 8560199059796312801302) (lf 17114718415) (lf 17114718415)) (lf 94560953106443))) (node (node (node (lf 109960827576454) (lf 105562445086784) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068532859376786292748) (lf 1144024264971190324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 936849886690279432) (lf 14966972619) (lf 14966972619)) (node (lf 1153061708850118878) (lf 936849888703545382) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14027071633) (lf 1117015860944044039) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 900825484362317888) (lf 12819308711) (lf 12819308711)) (node (lf 122610379350219) (lf 7010528436916257636364) (lf 122610379350219) (lf 122610379350219)) (lf 3522861)) (node (node (lf 10477894764999764770828) (lf 1035913683047989276) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 1605796) (lf 8560181044298291658772) (lf 1605796) (lf 1605796)) (lf 3482023)) (node (node (lf 1008911880453062800) (lf 1008900880973856812) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 936857582399258694) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385143260282928) (lf 6494019610548032061466) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 136347495235595)))) (node (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 9371846803936382615596) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 8559955857719852957704) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 6494001599448057430048) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 1035937872303685643) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 1035947767908483124) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 6493920523659648335884) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227913) (lf 7674701315354766327856) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 774704903452196892) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1144019866924793920) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6493929535256949604372) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 8117288054694580748428) (lf 136347495333928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 7674566193072293806102) (lf 8121032807) (lf 8121032807)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 123154362794036) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 8265123224305089069100) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124497688531386436) (lf 828750301493461000) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303956300009) (lf 8560181050895361425440) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302667) (lf 123154362794068) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 8043681238323460374586) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 8191029985643268849676) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 999907981276201030) (lf 3162395) (lf 3162395))) (node (node (lf 270359) (lf 837755298369716252) (lf 270359) (lf 270359)) (node (lf 855786745484361882) (lf 1035937872303784008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9371954918371161129118) (lf 7305631310497920057364) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490125)) (node (node (lf 10805829787) (lf 112155823800360) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 101164197568520) (lf 112713432342661) (lf 112713432342661)) (node (lf 1949898) (lf 8560081966206000955414) (lf 1949898) (lf 1949898)) (lf 85767544340491))) (node (node (node (lf 581639) (lf 1008908580172857402) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 105558888153140) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8560036922513145774088) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 1044936279626416164) (lf 1810621) (lf 1810621))) (node (node (lf 3288473609) (lf 139647037456470) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 1008908577555529786) (lf 3557187603) (lf 3557187603)) (node (lf 991317) (lf 6272613637970259607564) (lf 991317) (lf 991317)) (lf 3326247)) (node (node (lf 120409073901723) (lf 918820091528314908) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117051) (lf 1008918473160163404) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564942032) (lf 8781442893991406600212) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342687)) (node (node (lf 87046201075363972919820304) (lf 1008926169741606952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 909815093511405600) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 8560289131788860375062) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 105562176487464))) (node (node (node (lf 352267) (lf 981890277923356683) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1008918473160097844) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (node (lf 1148553160883421374) (lf 7674728331454972461094) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1812127763) (lf 1144037459110920203) (lf 1812127763) (lf 1812127763)) (node (lf 16577405095) (lf 9371846814931498893376) (lf 16577405095) (lf 16577405095)) (node (lf 121510733373595) (lf 8781415867995595816972) (lf 121510733373595) (lf 121510733373595)) (lf 3473717)) (node (node (lf 1279039888305586188) (lf 9150566931048665137180) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 123151745466452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273252903) (lf 8560226080294565445652) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 6124949611188743929864) (lf 114912455614661) (lf 114912455614661)) (node (lf 958515) (lf 7674611231267590848538) (lf 958515) (lf 958515)) (lf 94561490010123)))) (node (node (node (node (lf 1597579) (lf 102263909990452) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 9150503889449974857772) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 6493929528659879837704) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 828755800662294560) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 112159246417996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1117015860944044084) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 8781541988576371720240) (lf 3244301) (lf 3244301))) (node (node (lf 10470203538) (lf 9371720694350722990108) (lf 10470203538) (lf 10470203538)) (node (lf 11585104751532957843482) (lf 9150593972437638709312) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 8559964871516177481748) (lf 69825364451415) (lf 69825364451415)) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 981886979388424232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 1144037459110920278) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 6493992586751244533782) (lf 57731273269289) (lf 57731273269289)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 136347495333899) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 9372062976718496792620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 8560009900915381501960) (lf 114912724082885) (lf 114912724082885)) (node (lf 140754200477928) (lf 8781695102167609573408) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1433735) (lf 136347495596043) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 918836584336949306) (lf 4362477609) (lf 4362477609)) (node (lf 712789) (lf 6125012663782550487052) (lf 712789) (lf 712789)) (node (lf 3391773) (lf 1044949475108126800) (lf 3391773) (lf 3391773))) (node (node (lf 172041) (lf 7379562406379015110684) (lf 172041) (lf 172041)) (node (lf 12953559213) (lf 1008916274136924232) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 8560009907512451268628) (lf 6510338129) (lf 6510338129)) (lf 3342673)) (node (node (lf 10671579287) (lf 1144026463994478632) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 792710508485935116) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 936849887629803542) (lf 892973) (lf 892973)) (lf 981870490002604060))) (node (node (node (lf 1630343) (lf 1116994971498381370) (lf 1630343) (lf 1630343)) (node (lf 59926403964965) (lf 1144019866924613684) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 7231916385199915925512) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902529118) (lf 828759099599880230) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 1008926169741606923) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 8486484160886587736122) (lf 12550824099) (lf 12550824099)) (node (lf 991305) (lf 8560009903114404757516) (lf 991305) (lf 991305)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 85767679016988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117023) (lf 981896874993303628) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564843680) (lf 999900282278887444) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3539297)) (node (node (lf 106113677893777) (lf 1144037459110920232) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 101166210834470) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944145) (lf 828750302701420570) (lf 7449944145) (lf 7449944145)) (lf 9060384808))) (node (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 5772050484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223437) (lf 7674737322161552801800) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 909828291207708714) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 774704900767809564) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 9150503900445091135552) (lf 12013854871) (lf 12013854871)) (node (lf 120410684874907) (lf 1044936278015803404) (lf 120410684874907) (lf 120410684874907)) (lf 3391803)) (node (node (lf 121506840682651) (lf 94561490010152) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557171377) (lf 1008926169741606996) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 5903651740395191353366) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 12013838499) (lf 7379562415175108132908) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 8559919828922833928200) (lf 114912455614601) (lf 114912455614601)) (node (lf 974899) (lf 936849887898239002) (lf 974899) (lf 974899)) (lf 900814492534374444))))))
set_option maxRecDepth 524288 in
private def p29092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c27343218c9a0c8218fc64d063d0c76326831c8cc3192433046658c9219923aec05b1f011cce3c6878a8e571e3439946e78f1a1b9a35fc78d0d7d1b363bb86cc8d4f1e14353471b8f0a1caa38cc71b0e311c1e38d87068df71c6c37d46ef8e361bba36ec71b0db91b1e38d86c68eb71d743ad47518eba1d423a3c75d0e8d1cde3ae87368d8b1d7436247358ede1cd2304c7990c111d5e3cc87608e1b1c343b147558e1a1d5a367c7550d9d001e3c380068e3b1e1c38e46cb8f0e1b2a328c7950ca11e3e3c986508f171e2c32847758f221942343c78f0ca118263ba8608800f1a1c0034f9d8c2e3e727dfc64b1f7d198e32486629f2f06ec7cb4f4380fe3d0a79bc07f1e6d101607584049e1303bc784442b810210aa050c07b0141027e03d809e84470174111425580fe0952775c07f1dd50f3602f83cc80df0164037409d80f6027204dc07b013504b602d812c80d701640354edb80fa3b6a0aec07d02b9056e03e815a82c301f40b043cf80be0f3a1e8c05f07a13c8e1cf8f229e0b00fc7824f8381d63e0a7f6c67b0cb11bae37b81978ede1baa0cac1970cae06527f5c683067e3b927f4c03b01be3c3a78cc54f1e313f9e0c4804302490f4e02f83d28e171d543854f758a3a28ba397c70d0e5d3cd601f8f348d6f1e1435b46a3851a03447ba825b0d453f9603980d104c200cc0434fe3850a3f8607182ce9fbf06e406446df816202d429d42418dbe0902356c059007e01aa055c6ad01553f7601f8f109fb710040354f8b9f16022a033c05b025a00340334fd985420b3a7ebc7730e361c641bc472d8f0e1cb27eac07f053603227e9c05d053a03227e8c3e909093f3e05a80c705953f36015808a9f9702d416746ab81561aac34b80648d631ac405546d58162030c16546a78d4e02aa351c0870d461b527bdc00701563dec34346e38eaa1b8a7e4c05b038e04b238fc7770e3d1ca638687289f173e2c0554fc7808a09ec7e2c1fd042d1aa635480aa9f87038c1634fc180923e627dfc4a50a32139a7dec1c11f770a7c1b64fb381863eca7d1c6131f453ee615b83789f6f0d341b94fb58f361bfe3c686fe9f6702c4167473f81da0b3a352c73f0e1a1a921e5c05f08ce0e641e54fb180920482351c7550d453ebe14e82ce9f5b1df43894fab8c6a3ea6328877b0f1a1e2a7d3c6f70db71dbc36d4fa5816202f47c04fa38c3618d27d0c79b0e9b1e343a646fd8dfa1e64387877f857e0dca3bec77f0ef91abe35780aa8e871e343a14f9f8c2e0b541724f619ec21bf2331c6230a3a198a7cec2d505c5019e07380669f3711dc29b4f8981be3e227ccc1fb042d3e5e1bd80e703cd3e5611f86df81563dec36f46978eee1a5a359c05301561acc0944f938f321bf27c8c61705c63da431a469d8f0e1a72776c6090ca23bb43ba4f8f8d22198a7c6c7870dbd3e2e35387850d353e2603d803b01351a2e39480ab0d161ac27c3c6ab01551c8e3bb87229f0b1b543aa87269f0700fc7864f81807a019a7bfc0811ef3119406446b38d661ddc3554765808a085a35cc7650d711b467bc86d09efb1e143684f7b8f0e1aa20afc07d02bd3de63c286928d131a2436a4f778daa02ac34486ae82c701f40b14f7583ee08620b1c10102c501b602c806c8edb17b4347c68f0ed93dce02f8399079d3dc60088025042d01a602080688f2f1984348c7970d221e263c486509edf01f40b14edf8c363b7a7abcf570df9080e10186109edb023c2294f6b828a05c27a5cf4b0df93da63bd86f38f1a1bca346c77d0d1a1c4c1b94f67855e0dca7aec6510a8e3d743c54f658c561a0418986429ec73c940134f618d221c3a7afc1d506e93d763c687589eb7192433146f58dea0dd434687129eb31e5c7abc7990de13d561728f278ca23c9c37a47458efe1d123a5c74b0f321af27a9c6270ce13d463a8875d0e093d3e3cc874a9e9b1d2c7a5c7990ef13d263608f478efe1bd27a2c3410cb13d0e15282549e83142c211844a9e7f192432f85eb093b1e5c3cc8766892b125405a849c9e7b19e43204f3b801a008c1de4f3983fe07f419a4f3783fa09e412a4f3580b203a40334555873e1552799cf29190e0f8463f4f3186760cd2797c0b1016a14ca384c7850e113cb633e8f2b867e1962794c3f107ba320a392c05f07951ad639287650d693c9e3bf878e9e4b07fc3084f2380be11b41e54f218c4e14c278fc47701913c7607f84aa9e37143c2274f1988d23c5e0de85329e2b18a43224f1381ce06e40f44f1181ce3c3e02c806683df143c22941eb83de02c40f54f0d80b210240354f0b8c4e190a784c54f1e0f11a424d4f0580b203a40354f0380b2101c0354f0181da0b3277fc0ed070a0b3a2aac08108da10aa2a9c5550aa6196277ec54d0a92196277dc1bd03ce07a4341854b0cb114d6040839b1df914c629a80c50a6110162338efa80d30164075840500d13bf621f846508553bee1ff849a9df319441b9878b0f1a1c4277bc5131deb0d0c32c4ef38a261962778c4e51ddf19443a58eed8f321e22775c20104a93ba61358ee78ca21bac3b787909dcb143c32c4ee381fe04240cc44938916124c0644ee18c26186c32485910b2616542e18edf8c6a19843bc8edd8f321e5a76dc10902b93b662df82bb0be53b5e3258519094a139276ac5bd086d3b4e15d85bf04d53b4623e848116dd) (ReplayFast.packedGroup 6 0x1d403b86590d022f4c440819d033e054c0e58859069a0c7c37f87110fd60dda820c6150ee92f4e286905d11f20c8c47d807500ee19fc34088ed110241044098099115216f481b87311f262f4c0a99066a083417447c868111020c8c47d864900e601dc2df82bb04de1bbc82050798a1a06045e9c32300ea01e403b8bd3084614146fa85b7054e11dc2eb4bd3864623ec29e864900ea01e403988a90b7a11fc21c87370f1e2f4c5e7846520ef039424c50758d8e05d2839c6170ee91fae15f87eaa0e31dd434785f2a0df039404f506d808e1114835c39b077940fe3a3878e912f225c81f88baa0d3147c276506790b241961a6831ea0c716f434350618b7a40da82fc50b0c36108c28085b70b86145c32f505d917612f446647018e023d1c7cf505b849a3cc23d2c50b0f49416628d84e8a09b181c190503d854a0db281dc71d0e7517de23f83258b7a10e2191c3230cf623b446684b911750c8e2fb88ed064a238c2848322864b40ec32583250ea217dc476850f115222ec2de86150f1d40ee192874f0ea61c1c0cb903d0b7e204c81d8658a07b01d403980770cb240ec409826f057640f4440503b80ea01dc19d903aa08f0cec32c503f897623320edc1e103b603225e8c07300ee0d041a1888110262f3615d826e864b17dc476903f208e238c191c5271176185419288a9179a14043058673068e16f42fb88ed0b76196419188590c9a2f425e6c325115216f445d86150bee23b4293904d0ce619bc1a385b50cb22f345e85049822e05d25e6c07500ee19348248bcc97a301d403c80730f1e194436287370e0e10e45e884790f8615740e58172a09b189c46684bd11f10c962fb88ed0a4e0c943d2c4230a010c9621185f711da149c3d280710a0a182c33981c10cde0ab42e7865901920c94248901f03c21572824c32510b1411e03a8079208d40fe03a80790a1241622fbc07500f217dc81f90490e0a1d4482d5049a07e17dc82487c30a264132824d03f0bee01d403c9049110240cc35e8f4f20b716f4454850b20b3411c4715057868e0dd2824d03f0bee18bc03a8079209219cc28b90570d7a3d3c27488e30a16413282bc07500e6414e0ba883b022e22ea826c5bd115140fe81f8859209a1f0c03a807720a6204c796883b11020b54819832120ab3e4c35e50538b7e17da81fc5f70cb20cec81f5051849a16e2826c5f70cb20d0c81fc5bf102540d63a884ea8bef17dc8268881207e216432c807300ee40d419d86c3102620ec0cb827104161faa81fd03f0c9a01d403b9050a09b01d403b904d10b2193441d8617209d414641d904f8f120b547c98320a09b17dc825c3390cb1412603a8077068e0c7c1ab8858a08f40c445d5045849a0cba5e8c07500ee0cf418f88588bef17dc82387c28bef17dc440807500f240cc36186bd0d8e1cd47a7904511c6192c27585f50ca117de317807500f217dc42c83570ce6145c82488e30a1613c427788a917a22f3c76a9036a09301d403c864b09d21d4481f878ea08f01d403c850d0a2622ec47188a9206240dc821c7350e9d17de326862f00ea01e403b9043063e0c841a385f70ce61dd43c485170e6a3d3c27488e3208b40dc28588a8a0871c1c820c651207f185445d503d867240ee42c883b20730b54190503780f201cc23f8438a06701d40399032a06b01d4039833d0f8640ce0e98172a063128c275502f80f60384064502d801a085a815c50b0a0d40a6023809ca04f036406680d719f54096288819ea04700ec04e455f89f63b6a2acc55f0ca61562810c0e91e070104781501f82b6057c0848500a03b010c090501b88d214e22c1c02301fa03fc1e985830c214066317866e87430e84308424180ee0a4c18c8240a02f3e141de43898ae60f3a1c1c3890706196280ac4a309c9404e07882cea02311643534fcd80923f343b7411d81f20472807c5cf0cdd40360748f28a0130db419e90089fbf016c7ef500b81e2125a1bec37d053e1cfa804c2d906693c7e0e48f1e8dc307d411f86e104213ffe2a28484860711dc7ff42fd86060bf4308500788e60f4a78fc2ad1e3d401623983d0a00707143cc500188e61c927ffc66d1ff13ff601081209ff70b5418d4f0d886a0222394c0eb1e191c3613e86588daf3e4c3c445a987321c921e3c21b0da61b5c38e87290e1a0eb41e384bd0b513fe615685d69e733ce410b4ff787320f4a7fac017042d3fce34b80649fe30e641e64fef807e3c3a7edc73909093f460c6809a9f9b00840914fa585e618427c7c6511f171c641ba4f85873a18427c0c1af0d4d3c2e33c8f0a8dc31b3437046918d22197a799c0e71e5300f47874edf9f4a04b276ac7370f1d1e6607c812c861f095c3b74307860e183418747959f0a0f12351c0730d451e4e0398f8a8f2319247c7478d81b23f423c5c6491dbd1e1e2ca8f328f0b017c7ed477780e63f323b7c049042d1d8e1f98f2880cb014403244ed8c9613b2274c64b09d1139632584e48433015410c408b80e6022a11fc077047d051e03a8146878f015c1e343c580ae0f12043c073010d106e03c841a8787015c1e143c980ae0f2210ec0550439086e02a821a8253014c094441980f21062044c07301111d8623f8ed485cb185c17242e78c2e0b9a257c615095d0b8e30b82e28c6b184c31a465f8c92197a18dc64d063513ae32584ea89cf)) (q (ReplayFast.packedGroup 6 0x16ea638c5c90ce131961ea80c1017e02bc02f805918e232046cc83dd07c20f646428c8918f6159c8ab91550caa1a0c8098871092e319422482bb050e201a8abc0190012111c1de51559b3202f4057855b09be234c18981e7031619628a9c15322a30b6419851158c5e44526f1cde3187a23c426988b6a29f17fc1724d8d80be01746c68e789d9b0fcc1fa8ecc982b016402f8c151822016c09c8d1aa21f0f548874c1587c6016460a83d52272016402d8c01229e04dc602514f8a9e0f7460951278c62164a6f1c53d1bc5315e8938c56a2931bcc1734de3987a452266dd14f1bc605ac66d514f82da059c664514d8c36197a8a5c4230b6d452626c84c111a5451e04c8452a2870cf41b6513d872e106289dc77b0de60b8a601c1691805449637a8f9e9e7b189c79e50cf867a4492730c62b0626433a61ecc3d227211e402f80590b62104a722c2bf06f1374602f805d00b2314c6d3ce45046239826c6c05f00ba01641ee83f318a530f605e913b015e07b461e805b00b2005400491431b1a369c09b813d024230026d3cd8d1ba2030405e80591876369c89e863e9b1b017402d8139028236346cb822f1b4e366a8a2c22b027e350a8a1c7e7098a1f8a6d3c0c1015e369a89cd1391192136c4475139898a132444a4dd1818202f489c4da78b62126a61ecc3d1b3245146e8805b00ba369c6cc85b11bae08bc8a1513b862644ea8a2cc3d027236628a1c7e709721f7a6ccc05f00b6016461484b5190130f689d88c91b320c4c43880bd015e01640ea81ed1879366689d8313119221c409c80bd015e016c0ea81ed1b3144fe15f8870a27744ec89f4dd180b6017c06080af0936374476583e3228312d4447513f9d7a18ac02f8eb700b6370425a80bf0c861a0443890130fc60afc748513b818202f489d913d8cf214e289dc0c1017a190c89cc6270a7144de09b8c20a26b04bc6104d359a6a04d409d8d189a6b34d40988d90a267309c0978c12a26300540048120a25f07b41a081e8a25b171432f512b86e644a638c87a0a24f0894633474f86861d3a892c50d02a60662891c13502763472890cc33045a30d288fc0bf015e0b3a88ec22f046e385a88dc35706720e3a88cc50d0cb1445e6aa8c0b045e352288ac05d00b60d9416c8310a22708ac1138e4ea223017c02e8590a21f0304057849aa21b16d42c5510b820e03f40cc510985b20cec198510787260f641e15105852e086a7f9c4851fe61cf2878c03b21e10f3623a83cc9c3b388c1158e1ca207172c2c55101888a43fe1cd842aa1fb18bc33844fb89f63dba87dc09b013e43e619e8ef2a1ef014c0d986aea1eb03840bd809aa1e702bc056839b0096009a878c0df00d543be1a1819b204a03ec7b747c386721f0a876d0ed0f5a04543da50ed8226044441650eb8e9605ca874c62d0cdd439e3418f2aa1cb00f4036455d8a221572851c62f06b6428a3f5c5bb0fd616da871c42308a141ae2b58569009a41aa870c2470b71437e3ba873508794376329841d089d436e28d84e49dab3b543b050d98686026414150d787620ee401350d5808e0282869c2091e4f185c79350d18c52433e3408640a19b1a1c7a382e2a19716b42b450c9868e19c2863c47d0bd53ab61d38eaca18b12342b050c380f6006c005807d02420672860c513089d42fe3bd90bd8b7e1cca693cd351a4e05a464c50af8a1242ba85dc07b00fe0a0a855c34100f601f485550b99a5e05a46485075a0ea194285bc50903d13c9e7938f9ca16b1dec859c6f31f3942c63c190ac9f53184c7d450af810201f429385049f533ea4856c5a30c6942ae28881e3033542a62ca856aa14f1bec3a450a58016007410b50a38cfa19ca850c75b0a8d427e3ba868f0bd542763b68774a13702e405682cea1331dd434785eea12f020403f85baa12b193439950938b7a1e3a846c6fb2119424616a8f54a11f1a3c3ba508d8f0618d2845c2a30402088a844c29d2109099e30b86f30e66099c1735087840a1842842c1fb0445420e0588498a10308dc7394e338a7e1514719507f8c42198283ec0ed20f706ec064507981da419e0de80c8a0bb11d41e85053853609d481bc1fd04a93e8625184e69e6f10c42178c9c97a70aec77c4bd18bda23ee347878091f304e464548ed9f42139a471c431011123362718418917701fc15280c89153041c7b74897809a009a440c67b0cdd2166318861083eb0a2c0fa8259047d20ee06380b50446003c03542d1868e08f419742c985a202cc16447139e8e1c4a3e1c35505b20cba3a7c5130132067a1bbc6810cb1047e092800d023d0c8e19186c500e60ddc3e1807520a50c8e19188fb0c9222ec30a878f112e1d3c2de885890270ed42b4474fa0ba16c447c437786ee23b482e88f90cfe225c2d8862b0c7d0dde44b837711c6417447c832311f601d403c90590e9e1cd42d88569074a0ed43b088a886ef417447c850d1076196434088810cfe23b4039807706ee204c2df82bb04de1bb439b88970b6240dc42cc569076a22a21bbc50d10761964466837710b1233682e88f90d02220433f88ed064623ec03a8077069a0c7c38387a10cc623321bbc15320ba23e4286883b0cb219fc476837700ea01cc03b9079049a330241dc07500ee0d0c19e88131076216416a83210e06065c2df8bd08fd70a9c79b43778a1a417447c832311f6) (ReplayFast.packedGroup 6 0x40e47ab8f9ca2f302fc0135177891a155a8bacedd20fd45ce1da856ea2e30eec10a856ea2df1df47d1516d8c261854543507f8b8a41fa8b5c1b7019145a61dd8452a2cf1ccc3bd8fa2904b013c4125165857e41c28b1c29b059d458626684b915dd457e2da8674a23b189c3395075899a133c25c8b42a09f3ed43304ec78c0e0b92719c64d209d38c630a811720e934f6718853f0a8a38cc2568d3c9c63447476385411c6144762568d750a8234ea7f9c0d91fe543be28890ee848306b412046a380aa1a8a345c4610d15387688e8e1c8b0711d42c14d95836e3652224c0330891438e28590e29e1b034c786507d853e41f2834c4a520d11e2e309878aa28f14348af439588aa0e526ddc1c31b753fd60e18d62977300c45dc4f538a26451a77fc2a11dfd3bae0dc812c8f0b03a43c24777819a1dda744c67d1fe913ee0e184fa9b3319e46cc455f8386157a743c6791ea5316e1518eea87b73a2474383db18b5457e0a98504a2bb140c3078334a2b701d403b9038a2b311dc8abc2a7019145563248774a27f192432588e8a273185c3268774a21f1834197510583c61572320c5ab0c820bbc2c650b79dce09ba81dc2d90611408e39b8770a0330d5c3384ff586b643f27e8c34721f93e660708fd09eef10ac2dd4ecd807e3e62765c477039219b429b4ec58cf619ca75ac04902452ece312861f0c462eca717c6310b151e1e71787869ca303a416747639c5e1d8c6434e2f87c63b3227dc10909f5378e0f982950431374606f90229b9700f408e4395872a10bc20c43cd8afa0f326d3c10909fe3dba60acda7045630526e4c2c905360a126e3d01906d936ee23784fd0a6d36be21085b69b2b05fc85b815c963f365458384bd163d365625c84c316153226126827e9857011c04d4c2987ce10d401a80d308ae0e4c61491070e421c8c38e873d075213442424c2987ce10d401a80d3097e13141d4903b0909309e25f84c509962e22345c07500ae12c40d7868b220d308e0f490e703cd2326037806d016a004439247f18fe222dc26188b08fe3133c25e88c8888f15e4882404f809e1fc464483e300b601641ea805d183a0f741ec83e1184e308c6158447183e443c6ca8c290962159c60d82250fc5365602d80590a9e306609e8c189b1b144c0cf46cd8d3e1b341084d6389fa057268dc4ab0c213226099804e9907182c3078310888f030405f80af2026125c24d82cb088e439a640c43f092d1fc63f8813f009d319615d8378831b063432c4c258d3a021a60ac2271ca130460048ff4977305b45dc4c0f84f6026a5dcc0cf01111fc6027805900be016c0998c24889309840454387867a05721bfc6fb05cd013e02783d5003200241bf850f0a220ef400a80090246017c02c838718220fb46b1438787c60f64607437f87aa44e2027c04f06fe0e1c5dc84490fe1201e0f9822504311fc660a87f10a2e0f5425888072271305602f80590f0e145c02d8c7f184a320c29f84b31192201e2ab863d09be234a224c05f00b60f8c6c683f31b923a742598448870f0e1c1f1804f070e443c28b805f00b6201c68d8c810aa605046ca480782720e1a3e6c6351ed20b92224c22b0fc50e1e02d8059182a0e1c610910f22aa0054004915d0aa50e1e887804f0a2e3054640837f089232243e684b1070e31923e6c05f00b601646128c830cb212cc33f87cc8893145c640805f00b601642248c61184a12cc4034449815e0f5406084970a2e320402c84b107b2112462f88078cb21a0c632444988f2159c2248287100e19642ca863d0d0619ec469887111ae3b6447d8fa2990319548af855a982b0dfc027851707aa017c02d8059181630446068c01096e3054632d13f0fc5305606080af09360e1e34186590702156a1bfc04f070e30545dc837f223d305632a851707aa030405f80af0936156c1c19012870f0f5406080af00b601641c38bb9182a308424d855322a9305602f805b07c604e46dd4bb980be45641f183f31d691fc602f805907c61e1c1ee8c86870f19641c3911e8f9b168446947a3896e2322027c04f07c6013c02f805b0f460fcc09c8dc88f47013c1fa8de3182a1fc42a7805f0f4638dc02d805f026a37323d1c04f07da378c60a87f10a9e017c3d18e2f00be016c09a8dc68f47378c60a804f0fe215243d185670cb22ee46328c811b5e0d0c3e682bb0fad36be60a80150012048a640c2af04563742632c015001231925dcc659002a00245dc8c658682046a5dcc05f00b6447c09c8dae8fe31e8c1ea805f07da0fcc7628ecb22ae45842ad47a387c604e402f805b1b960fcc2a68dc8809f378c60a83d500be016c02c8c6519021e1c8b18d8d18fe309464183e718ee159c62481f322b61a0c33d867f0aa2447c61c8c6101b608943d1847b009d1e8e02c805f223e31845dc87f10fda178c3c5404f851a0694027837104321e8c7bb516380b231941ea805b07ba0f646138c7922b6154409b8c3aa2b7456c2b091618cb2457e00a800922bb062c08d515b8032002428783bca2b3017c02c8c6d07ba31ba8aac137186d32061ea80c1015e125c6f18c1518ca32042b780150012005c3b78efd0686048a644c05f00b232226ccc6270c7d322663383e118c1320660a8de318ca00540048efd19020cf408d4c81982a378c632843f1dfa02fc00b80150012048c1a18c7b84aa))) (q (q (ReplayFast.packedGroup 6 0xa8416780b103c243ba7ecc343050a09fc0468fd8a60b11c4040860b0952009c05f91110bad4bee2de8fa8a2bb0d0c12685b925f24bec0a9850d22ba0ccc156866d0392402297ec48108fe2ca297dc24d0b7216ec23892fd08560e8c97d530397222dcc59189e10c2a16f4980c2bf21394bfe58a82bf13a5265e52e82bf132d4bf697c824d0b7602042dc83430132144c8b890d908420a141508213059e02bc0768027029e066a3cec79d22994bee126834305b2481442c8ff9065d4be612687c2a5ef144487352f1a5ea135497852f59606132457652e9a5d22c2a979c4d725d54bc625f8aeea5df2bdc2638b16a5db11cc20952eb89962c0a96fd2df09aa12fc5a152e9897e2c52973ca6f098e2a4a972c4d70996288a971d2e309a612f450752e39446131c50652e195da131c58152df96f6132459c52dd945612fc51951b1882646c478747ff809e1ffa96dc5570ac214ac0ed52d989461284587527ba4f61e2296bc6290cfe16bc31f48ed8c46147c25288ed0cbd4b5633f90c486cf0cf41b3814b0661479625191e4a3c3128c8f052d38922122406452d18986133c51152cf82a6470a966c6e70e214b2e3528484a3bf477c3434b1f963e2c42853d0a7095d4b2693d86f0a58f02546c652c582860662961c5fd09cd4b0609e82e6a57f04541bf52bd8e664aee3888c64a5731c646324f758a363dd295bc02109554ad62ca81cb1faf3f5c2f952b385763b64958d29506e547f639983470ed247f474352af854e3a1a956c71305c94aae33c8e8708ee44727fec00f1ff94aa62378532a54f054c91b52a581ce01ba951c47f20e14a867a78ed6a53f0e841e9529d857217c294dc569009a085a94cc4db098a2cc294bc4d5097e2cfa905c33d24154a563478714a527135453452918b2a3662947c5b11b314a362e1851723914a2e2a28ed8a51318b433852878b860d1c743528585760ae44d35283857e27fa92ac5bf0b2e171492a528185760ae44d551d583aa4754328527f857217b293ec2bb2139426615d9098a4f73d3c27352798a3a44b293bc2bb24eb0afc4c15273857e261a938d0d70ad149be16991b8a4db0bbc197526b8c422d02934c2bb0bd9499e01080250955499628b91a4a44700949114f7b816a14e2087c10f1ef5498e10589daa4c308242b6525f8a2e19ca7d0c1d506f13bbe7778fa0a4bb06640ce80e1013d496e00780250779496630182e2a4af0ecc2b751698a2602548b452558572485a929c2b904d52a8e30e8aa2a4a30adc1b9524b94d2134c541401380fa004c91a5223804212ac91151d3a45e0cba83ad1d320ea13746138b7aa3a749448e9924aa4a32ddc5c484c71669493e392858ea49b03bc7b6524b969a12ec5ce5249825a0c1a923c47f09022982922c4c314c9490e2618a8aa48311bc23891c8a47f13145324a9ba47a2a6c28c8a92a47b147428d8a8aa477137491cc4cb151948de19e922b066206ec0cc523586620ccc03f922ea46701f403f83329e2f11dc78b52318996137c59f522f85be0b840134f558c2e3d52916c4811db148ae0cc819d01c207b2914c2bb06e5489e0638532a44b19f41ab8672a4470b7c30852218b56191290fc5ab174d48768958660a437082c1715023a04617aa90cc51f2299485e5e88fa2a42b17142cb85eaa42716442c6921188ea1c92907c51f0cbd48367928216a34f12948d3520b82a6481a904c143240f0b641b28330a40b0b641b2832ea4071ccc900c71106f147fe0e991f902ed47f62e185ec887311fc0428438a3f7044417351d984c20b9a8e4c6792391457e19c915f0cfa47628fcc6170d821b1c7a386510c060b928fbc4a509c947d628f851b173947ce30d861f173147c630e861f174547be16c8361065d47b615b8ef8a3d70b648f4c62b0c21479e2608a22a3cb1294511468d8d1a18d28f1c2d9066d472e15791caa3c312945bd4f6d8a263db28eec6fb23b9477e7a391dd8bfe0b8a8edc23d050947661ab910e8eaf1d5c3bc50578396415a7b3c3471ecd475e2618a7ea3ab1c647dc51d3897a134c59f51d189fe18428e7c0c303cd473619e8658a397072c1bc51c98c4e19ba8e3c045014147161d1861086ff0dfc32851c386720b641aa8330a3833b9c138443b810a1e3c39b843aa37f011404e51bd8986257a8ddc4650aad46e610482e2a36f12a40ac85028c031be437d87470ca2180425751b586ca18bc33951b3822e3b1e76384aea363102c0208412a27744ec7d14f8b9f161e82887d10f0ce546be25e896ca35b0b641b1832ea3573cc419781c102b946a63148592a34f147c27251a58cf2447244cc04f1131468e0278862a34307041b6519f828640e28cec023002204828cdc67f0cb11e7e3a8879f0cbd4246326861721213d2e1a68fa31e963fea8cccf9f1ed23e8a8cbceef206146563168592a3270e6c2b4519183fa15aa7e8c5c31fa145be2cb912d0f3b45bc3ce4f599eb219828c7c3b5219546360df810102b9457e1ab915ea2cf19248b3514f8e661a1c3bd8f47229e18d28c2c5ab2309462e0e98176a313045c17351878b5615a281fd03f095d44b6310912ca30b18a42c551839e8e0b9a2f3c5e70bba35e28c0c51b0a3a2dd27a6c4a321b51e1e25190db0c363d323b1c7870ec545fe38983789e9b3d3431a517d836e0e3a8afc67d22bd45ee06181ec9eaf) (ReplayFast.packedGroup 6 0x67c0cd80fb1f614a4e013814f24692ece5d9930e9eb30d347ac8f9ca49313745ab42f985f2184289ad2e1097a134c5774d359a6a30dc89a8c0ca48f0b54889420d841a3e7291ec64d149d2b8e325864d15c548c611e8ffaa30301f403f8334a2eb498c54c516d8caa067a7ecc0811fb136ee29b8dbb227707241985113869a0c7280dd01b0a0944460a89314a21714e428250cd85360a842dc50b5837e04b26bac56b1aea413e02685689e1b00d478641ff83fe4a6a816c1c11edd408e010902c9fb30e6c01343a3874610aa37ac6f505c53ed630b916c85530aa41114ed7869a0dd275ec60b24253ade3188d3d0c213ab62e08272988f082c7ab48d791ae311c8898e429d5313749184e9b84163e7274acb0b069a2b42748c30d1c7304143084e33816602c41b64e019426133c5064d758b763f142b54d3d85b634f2573ca15147a133451548d791ae2b9a0fbc1f70b7134f616e8026990b013c3ed4c5d8556088a58ed1811639235e118822518a1230646084b911ad2f9697992e896e32b4c7ce8a88863f0d34827831e96db185c7194b6b89a62ad2590c34d06352c765bb851f16fd2c06268929895cf397c8898c5c958f012c0904ac3869a0c6c7da866495472b2428f8aca94bf14448cd49bf8b7a2af24d2c0fd01fe18424c8c0b5018a07b23c3c5ab0c5216422a6c2dd061114a6289845087b714342804241a16a3e8a0fbc1f70ad6084c2b4804d0b760e6c294847101020d0c1ed850d260a196434282410a1a18a42e691110c22009c07e910b020e067428181bd205d090629485bb03ee15a42b5804d04260f6c286839b260a11c404085d7017e030c013815104810f6e1cd847101020d0c21591010a26436415082cf015e03b4013874f01f6066a0fbcfd90a52159c0fb91870633432c83a41f78b7611c42eb8215042614a42dd84710102170c05f80b301860a8415582ad03ee1434214802702a212a4120c5390a0507de86c84990b764574215853700460e8c7b785bb21b215541a182830106159c10a82090b2a105c8ae854d0c5616c4308806b05a61e1c0fb818f03260c641ed824113220b8c37b86f10d1e3b747a789991e9a4bf44dc82bf0be1266655e89df16b1264669e8af887b7192416983db15fa2b0c5b68f9d069a45d437843db8c2e16f486643198b2a26441208b01137e2b1c59782bf09020f6c74b83191bf5090623f85bd204617da0fbc5950cb218f44cc89a503ee146c28e918125fa2d7c7568b3c83ef3aa475b8ebd1ce238047418e9100ae115c06e81f7048126963248617134a0b8c37886fb1dba19442de8ac316da277e1a6907e934b2bcc58c8b1d1622147c1e08eb69333264417186f70de21cd47a785f716ce3b5c5b549918c2e2b9c59089df16e22d3c32682bf10c711f498947878f0e063c0c989911332218c4d292470a36321471c813b1ae926965258995150629dc534834d057e0e9c74a4863952a29d4533899315024bf4431499994b629442668a5493232a845378a7d1332297c544924710c70afc1d38e9a8f0f196431e8787104a48f49238ebc904b4a4c5414787954229bc2668a888a9b0824342870d031e064c2a686170f0e4c0c4128f9d15ca34f456848258c921bc437d8f4f0ca216f45b78b691e9a2d6a3c3c6170f0e180c2ff82d50c6a1dec41287330f3a16f455f851f158120964d292fb158d1e1e17186fb0f0647c22a6c54d260629344cb8a5d14f62a7c1a6847f1d2d1536551854d26161dec15f874d132a264c4cc8f4d131d153652d8a5f14b21e1c52a45298b7611c4040915d0686144432c8fd90426085498388250ad20e6c215854d0c62173488885288a9b15a41cd847108564c1428880810bae02fc059802702a2140c2a683d320d63c3c20948258b7611c47ec915d260e085410982090b8616542b392490bae432c412484997ca41c2412c3430a22466c04088251092226443184290a51218e21583a310b20b4c4c8886305c61bdc379868f0e2217b41b985bd158a0d345b9486390c62c524c8c61725fe218c15f82e313b626f437d864b113b16f4328486395fe2bd4591847d0c464c42424c081132244ec2148529009e22744319309109114a6288834303b6009c2948151011a066a89dc42b0746216416982e30dee1bec34787830bda18d47d185bd0c3e2d9a877c1db019202348774991868602041578283011a26442148529009e218c15f87da8a53144429480c8932310ac1d1885905a6264415f82e30df61e0c31a8fa30c3e27524c8d13b25dd0c9623e8324904b0d0c288919b104a29344cb8a5d14f62a94536834d08fa0dcc94a85f0904b2094288808106864b9c98682af050602340648991085214a60a68529004e4c562548502a61b4c2c98652e79f464b9a986ca5f14a616f490b530b8f021e0c34787190bda16f41b98a7d069a290a4c8d30d057e26444c9930b13314c3652f93150f3949262dd84710686144432c8fd90ace457498382150426466c05f80b30186173415582ad0b664c34924531594b2147c52b5149a2921da2989c5bd20e14c4657f931116354c0e5d6864b26054926215802324914c4628f85bd1e7d492618a9248a3e318d47d191f0a61f18745d1530d8a220204214802702a212a4281854d07a63c3c2064aa38c6a3e8c551530b8a3e1e72984c34d0f154c1e04c90d90846)) (q (ReplayFast.packedGroup 6 0xcba496c965022a24b261fce1d224230fa627c115022624c2626c11112c5242648481d503a2240a484c9ad039e242229bc5372216032260bd117189a305c1158d4e989b4ab41168c08988331346278e41188231346278e4118894de64d28ac6a6ef4ddc4af84d5129d4dde2649375897e2532627cc4d046608d41148c4e988308b462053738b8209c2935c62324d54dc6074936f808201aa9b6c0e900dd13be22184ef26654d2e1a6934aa6d71c647db5369822e3d529b3c1cf0f1e1b140b853658a223fb2885c0bb016e020403e910aa55b08bc11b8d48a30312ac8f550b9867246026edcf5109d52f4e2df8bd2887b021421e4d2f85aa4ab2690d0b91a41335666a8ddb02d634ba720c22f046e08d472052038c9a074c901536385b24602698c07f00fa0b647984cdb868e478a601cc031809310e66d8d3097f7310c9b18bf504b22fea9b1c25b04ba31129b0c07f00fa0d948f14c5980fe01f419d833298872fe4621826118b14d1e3169346a6bf008c253902b260614029aec33b04ee0a7c19a81c1019148d619d92350492474a91ac02702b248d2170c023049a0b8482885bb1e6211c40ac842aa6b7093419d8c89050a038c04e5359855a16e27fcc4711ff14d5e7e9858c84370a3410d535581da0a1a9a9c979022e2e229a8c4dd170d4d3e4b38115125d0ea6071819e807300e41d4534d865a157c308534b8c9a3be2748c309061a0714748812ca1930dcc2e190c8a693092479853478b92162a72ccc4b07c639629a2c5c91d114c46325868683d3039c0f446418cf2190474351d188fa17ca8a6c5c31d11451e23b9310a27717248e44e658846451a72ac47708de16da724c1c32275315e31685c90b1931367248c5718993926724822b044e3952724ce49046239926ebc1ab035e375a7fac51b2299027e284851102b900ee01d809e9bbf474419a4cd9849a0ccc19781071fea16ea5d0cba11bbe33629a1c261000a000436986cb04212e860b68cd8971b2e8425f8b8ca6830334032533f88ce0f42727ce4f1cae3a4c1128e729c9f393c11982291cbd393e727822d1c854b0e28d8edd1e9e4b0c32f530f8cfa4c3c3394d378aae03bc2ad4d31993e34dc0b48d289a47348c0b48d30888f32746498c9f08c607cc1c983d9088d336666c81671989377e0b58dde8f471e8c2f9520d807e483299ec5bf20e11b3601982610d9a112289bc141226d4cee0a08137183d306e0a0813718354ce611182f704054cde4d2811aa66b0d040cd5087a10e0952999c46f21fd0806100857f0445361e8438f4287ef069c6c343cb87ee0f2a981c1c302b522f645e930318154cc603b807519814cbe0b4803301114cb61a18a5e9b9318fc32a8dc9059d4cae07381b903d94ca633f8560a64f16ac2b54faf81d23eba915d22b0372066285ac10121694c9601e8120a647039c0f6439f88da0e7c1e9512ba0fe0afc8954fff87ba3ffa96ec423205546ee29291bb0a013d267a48f6aa5ab088410b52a788de10aa92fca2b09a228f2900c4dd09ae289a8b3d2e525b9457e2148500a22b184c8b35077809a3f62822c44120ed3de633f863e9dab0824143418f836e01f40778f78831b063c0c64e9f83020572355c0510d5536e62309106987b115c25a910691f7039c2b048f580fe0a8c06448d388ba0e5c1e143a987260f6425683a8917b04ec09a8d1690af215c388458f8b1e22f447a84dd11a523d63f888bd009e4a3c44748f1868e497a460c257010d0d261a48372917b13142c743ab8e3e0eaa3f8c7f10b1e2304478851d097230f445e48f18b1e134445848eb8b7a3b52460c8c10b1d22de28692a6912b054c43dc33d0661215e37f831c906f05147df480da2be140218ec2d506391f9e05e8015209619641a0815a8f4723ec31a458f8b1e1f9a3c3c33b2089163e74f858f00be01743c3458f8b1e030405f85d70f4623c4027928f11291e8e2c780c1017e23ac30e85d7215a1dec3799115106e215a2c7c04f112a2034478858f11d6166c61e8517239223d402788950b1e23ac2e2805f00b616c46ec87a31d9d163e02f805d0b5e163a406c87b1b7223ac4068e8911e9203630e90ad0ef61bcc2e29127101a20de41b8f9f022a22da406c80d20a2215a893c5a3057216fc90b4db980be0174893487b80ba017c43d858f009e22542d78e9e90f721ec05780bf059e23ac6dc8e9f8fe223c26dcc2bf00be016c61e8517239223d42e28e9f0f4636e28ecc58718b945de28791768a53026429451458a1e4b52882c6832209322619d8c8888930344224511d8cf24472888c50d22212b8e3248ae29dd703e47754795844e4512320c6290c810eb601b83e1072612b41d644478af21e54223517f84ca4762133d17f1f3d0996327826504ce48028ecc7330d0e1c447a391d906f10b0e16282c301914c860259016a23b189c33782ad22394c7e31685d50ce14c76252814509cd4c6e2de8732a633045c7cf53179ed64c567a48f9ea6230a8483c530f86be0d7406452ada55a3b5a986c7c306aa09d41c7530b808201b2984c5b918b6164a983c34d2439004e19e807d00fe02dc05c90090025027e06f809ea60b0d345205179817245e2981c13b025e307a97fc5850c214bf625184aea5df07241b652e98c621642973d03d037607040cd52e1842615aa8bdc0b322f54a6e0db8f6ea533) (ReplayFast.packedGroup 6 0x5843395009a01242ac92f84b90b62283a92fd0ab201216c450650aba5a242aa7d5c6131f5548061ab81612449479e23f93129faf074c7eb50aba15628aa8a1c4cf215712e45195009899a479a7cdc5f30d1e1bda78fc617257d3b2e1a68662992342ac78f82ad039219b47658f9b20120d0423b835509f6324434183030c621844174839101e21582855c1c90cda11dc29c90090d060ab40e4866d1d961f9c7cd5009855a07243368ecb1f3611dc1b681530a753e6e0cd933522853b2e28685111d953c7e33681c9055a11dc78f88bb00fa402499a90ab0a1a3e6a6d4c111022a2502645cc8d0ade438c022827b19150e36316852b0ba619ba1c5c3b50ae1058633e838d0716451c338415b82b605840e185009b3b020c12e8d9d04c236a28f9c3a10e49473e05991ce925b24b4089811115094766341904a919b155420684650855117e22f88cca107031484151c18336010c0cc51ab809201140ce516d86760934170915d2355440607d815c9c2f03ec0db815c9c272da42e08a3a9c2316ec1428471220130ce23e8fd6986330c46198c35044e385a619c231044a30ca618ce13186208ac7085137865613ea890c03f00d9441e126833b050941ee23f85eaa0cf16f488a50118c2e3be27efd1c30f860d54080908b062138e60e7811104cd387e30f8b93063747cc70f861f0bfe186433d8671068e0d941ad8ad5161e38e415f83730e221bfc18d823d0b713f4e0e78f8e9c3f387c8f94f41a56217b2784c281050e195c2da844e9ddf16f484f4387870e0cba74fc61f0c3a2e5271cc61f1399387e30f861d0b922e52654ca3d08fe287a613cc271952135c26e8b769b93135c9a84d9f810211bc8334ca9984e32a45ce4d19891a07ba654cc2709a22dea0f4c1b703d1329e0e192a89843329c68c813f1841329e09c813318193296305860f0615328e62e85b8993f01743444c37a26e30da21dc5c1087532762e080852381326e1348c998dd60b8a64bc5c30b71324e12992709923072429c4c8f849a16ea646c4230b75322e04d80e51e812fce072809a91f3192c30a8eee907719242e2909c8e5f11640da86a68e4f0ab483d46cf81f63a7a35dcd8502d232c2350c45901a610c427181470d761ae439786a10832000404446b58ca645b234cc0db20210f161e285d68d1710742db468983f6225a2c0c4c3099e2c0a233c56708190f1623885ba81b3089c0f9802d01b208443678698877f080c111406780ce0efa020c0411e1d071614d83c480cf019c64781c508cd0f46200858110760f42334c4090b1303ac03743cd87320f321dfcbf311f207161df81c48b0f19b436f43c7816a1c921dfc3c719160efc47c8bf28aef19a4308456d8b121842094c1290d6a234a239c66b0c2107160e2812c888f422c2dc440b820a3ada1e3cc9905f30b7408282f8840315f41cf41c7820a21620e2c201191e071c64d81c508cd071e1008c8f026e322c0e3840b194908062238201078d119e09b8c8a888f48041df83c7878e2fca205c3c717e6019c64781371916326495683c717e6019c6478137191606fc64680b11e1e00fc02082950ada05045f98f03193a01bc2008409193e328c06d868a878f23e40a081b9191d0f1613a82ca877f019c09b8c8e872703b47ef429785fe18447c28105095508761cb83c480cf087464f8067194e0efc65180691fba15b210ec20100ce329c073821d19323f746488233192e0e1417b8dc90629087610e91d9040108760338ca704020164073821d194a06f484b847301920aac14b8ca8843b08742c38200843b32a410091211936197428b8c8b00ce329c259821d0726119c2ef8ca2872708040338ca7212e039c14bcfd30bc2325a10ec2012242030c062840b0446162433b89d48403324c0338ca701ce0804654821d192e3cd40378f0f1922010411485df088e0ffc651421d80ce387a100cc9300ce329c0738201192e087464f806f07fe367a10ec067194e08b41df8ca300d232741c983e10aee0a340738f0f1fba00a464881f3078d080615080e724be0b3a033d37d193e08746548e3900ce118422b8ca519461024784406781ce3c0c64e829719260874654820100ce441c39386891fba4dec648537d88024a929bdc1f30432089471ccc991dfe325a081c1031c711b463688064a55b0bd464948979f0a225a900d20119314096080812c992b0cf48124463880e4c2a100c28905160a341488c9519260804654440b804a08841e94297843a32a4155857f0446003c788421d843a102c64b421da04232742318067220e1c9c3448f351922087414e92ac843b324c14b857903e60872205c0e700de102420552ad8e7e497e1c28c988817178c6514067896a322c0dc806681b3036403243bf8b2a039c1df847924be102c037525f80823c42900c2f51915476617a8c98a2430bbc64c4e1f8bc2329a6cfc5e91945353e380831c879b0fe41e64d27868602340cf45438a86387a5d0cba11a4d30de61b81391b21344e09c813f0282344a655c33b1a9d0976655825d04b232ba655ccab04b6367a4a3c4cf022e251a88bcb0b1292045c52e510ba402497a487d10b122e0454487510b8222044c4f44f378a26112a6b8cf371acd32866508d710866328a650c435085e32822c3c47523b2161c01283d29c83012c0914e1d88ea0f4a6a7cf310382)))) (q (q (q (ReplayFast.packedGroup 6 0x32bc6d881670d41037684b80691fba03740d08133027a365a0d0c63100b20bfc0e3868881bb3f740348d3b026e347417a8d5c8063262c15d89ae803701a469f801b1ba601a417a8ebe80370bdc15581fb18ba15cc2c28f35088e0f541fd81ab1a7e366c22b803f00b20ec41da801b00fe49249508305052e347c6e78db71b16087406e87210d3a00c465c827b007500c6018816b11c5006e1d881fb05ee31742b98f35088e0f541fd81ab1a7e366c22b81a100fa01ec00d8d1f1b9e36dc6d68d8b1972087406e803104b605ac6128720803700fc00d81fb18ba15cc788830105ea0bfc97f84ab09c23a142058e231d423a6406d82930359102e06e828b1d7606b603d807100fa115c02b821d0e421c8c3968f8708ba10c468381ad19a106861d882f703f6317479a844707f634fc6cd803f00b2492486b840b076231742b982ab08ae015c1ea8dcf1b6e36b4950830500f2087406e828b1b161c8c7c381a11bae06b423b853b0cda371217bc03f03f60bdc11180b31e1d111e6e182f7088d370e1cd803f00b207ec7ec80811a7a0ed48ac4d9b9b9a0bd475c4ca3a116328a69fc13703563f740998d3e860b0ec403e90d702123ada17bc3fb1c5d06ae17b813703550bde02c82f70eba03e417f8305015a1a2217bc0591b863ca417b82eb015a337e4d286888d6703e476f41ab87f63ccc71b80691c76115c01f81fb00b23cd47878fe91c4602b405980cb19be421403990d701ea0b7407c80fb01fe366c6f392ff096a06ac71f82910d65171e80980c70b8d4a462de847f252217ca9d4c5b110254e462b081bd0aad39069c89350892f19ec762855b092e155a6f0ceb51c8215ba6c9cc8f08e241426bfc6490c9a2ba201bc0370dc10fde12585b8834b0fdc0d581a5036237821fbc3f7034606b46c943f787ee35fa1c3c617022e0dfa19bc387066d4a8602e8027044612a442c515988e2317487f84a925fd434e2d68e2ea0ff01fc8ac4f8180ea3e027d3caa10a3e2a327d2c51b0a322d127c5cfc906213bb626984cf142533c654984bd151130ae5c884d1176125ee69e8fa48fd719c48a386728f8b2164111470d80ee0a2c7c345c781e2126a2b2c07700e633c22b1cfa704750d2e7c5907e841b113c615844a821f0d0c4b88967021e12ec4a9410f868624bc087895d076a0cec49d89710cae19542b782090e1a1fac6458f9d1a32105c4bb86f1254225e2087c34312e2259c250892f067624ec16a864d0c2e1f143e4833f1292434c4bd86250b7a19443ba8eed0e321bec34785630aca24347d68e450b3608342f690110be63d5406d85c708b60d2c08753a784123e72869c34312ce25c42de84bb12a60cec1a1893b0c9a24bc8699398a74b11c487f51f38b7a1e222c9d1f30b25215e0a18856a747092c10353a18ad60ed42d9523fa47e20929cfc64b0c9a292291fc4db247d3d467a89058a73b11fc2f9514f8c26453a9cdc61d0b3a18d29ccc5ad0ad5215e42b8374a72f11c42154c01826e30029cac07b05014e4e156836c9f5b0afc4864c4f86ea3eb47d149698446422c14e82808bcf313c4b481111511176e2f38d530bb6355a49ec93d05cd308e1a1865701ce308a98ac145022e4c529c8c5cd0b6d49c69709270a59305149648f9e927b293c49e811715a54e3e79d8e40a71b0f540324f499f3e073c7a4538b81c2079a086c11723f204329a7d34f02260444543538382224e0a9c4c34d0c921e243c88f930bfe444a71ec9e1057e2c8a712c5c50f25177e2ef8e210bc238f22efc5e90bbe38929c3c6150c2e29529c2c6150c2e263a9c1c1cf1a5d492616e92709b03135c9244c2d9bba360409a8c2ca6bf0d3489553418c7e0c5298ad315021944f62b783f90ad505c689e8170a663059c76b532f8b7e49a224bc0ef092d3f7e16e8fde883f107c9af4cd9867633628ddc0cf265d44f628491baa10308ac840445d88ba44f2822c02b268136e6232904491eb12c46dc401f80ba23d2009c01f00252ece3198bb2a2ef19fc8bb438d8cf60e3270bc1791c2d06fe039933082c706fc0b14dbb88de36ea949c33d252542662df90988c0318543004ebd894e3af2986c33f2619004e00580129767186c5d952dfa6264b7a862c50f2189473628691cca7032cf45a5851d168d455e2db85bb08ea455a894c0e120513d8e30986171531329e27e8ca69d8701247b14c8188ca320263fc1c1117531de63b83e307ba0f6463c4c7798ee0fb41f38c7e98ef3b0c1f98c76a1a3143c24683b50895171e15a85c70bd9058633e81609fef10547fb84129e0f16bc86844699e0e11a40588538a0f7422c19747938b7a41ea0e6c1cd0f2508861108206986716f46194f5b8c460d347db91291eb54d0e2878feca58b051493d4bd197a218d2929c10b258934de2df91148bbb17741b947278b7e1a1a24bc46b0e4d0b5e2d58e60841f16fc92941719a6e125c2ab410d822e05c2003c22503e60154130803300e61b4c9a1869d0d96001c7f28449041e0b5c2de810d1ea94dfe0428ee704e54df62e485b6a4bb0cf4286815324b94dee26b8b7ca6a316ec2db9335854e175a989c4df09964b4626b8b30a52f2c047cad297166a13245bb4d9d80ee3e5212ecd9d04ba32b295fc0ed03d94ac615f87111f6d4ab61298206a4bf18ac9bc856e90770afc41d50ab9c32368c09a8c5082c3) (ReplayFast.packedGroup 6 0x2206004902e83b700240ed40c980120322249c0090925009e004802690e3023c079486b83a6391242dc11326ed20f619d883c909f073c1bc483d849a4812416c0090cf64b6a40ac1cf02224492408d01f0a09063e00480990e9e3d4c294818f033920361b9823d055e43623ffc5090c5e10421bbc3410a260dda3fcc34717a51fd604c82848fcf020c0ca47dfa68e15549be4175828a02140ba47c78c160e8c14b900e8f6b0cfc1c847ad8b9e4722050c0a121aa01142b740c18c9203045a284bf16751ea68668fc28a732d1425e8b3a82e311dc29c40c1818205c494b43278012473484b811b191632341dd8253064e049a2c7c00901ba457c01341718a1219ec29384110c161e940b844118012149c857849702cd0b2e53284bd14c5078e2e4905082cf149c440411b8a161962081cc65252a4cba060c64b017f2cf425f8b32817b2d1c2618b3c815f08f464b409f94c22c9408b894a813b489430585091019026e2e490e880bf0cf41a189f480bb4a6c0cf405b8c963bc202cc32b02bd013e07691628033040c096400980123d9402740098fbe002444c800910d5005e23f8eee802b3154625822518c500262c7801900be016c00a90ed00ba016400b8009042e02fc05782cb009e078c09e8c30802b002405f80af0596005404d8121009e078c1a086830fce066204dc0170012085c00a87a902361eb4105841080bf14443e384d70f69016e873804e8033016c00c805f001200540b2811b009e0cfc05e80af00ba016487390ed013e143c04e828700ce0e140b3405f809e005400c80bd0412439c04f850f2386017c42d84d7109d017e02f883d09ae20b202fc64d1e4e16f445584d7113d016e0b2800900b6016400a811b1841006605f80af00ba01641658c1111ae017402c80bf015e0b2c6088c410b2a00240b2809b009e1a0c00b939900321964825838104aa30c402f88150fea20443fc861d05aa04443e64019817e013c06080bd0032005400b8509013e143c21591c318f51f5e3258faa8823017402c8d41180e08ac6a141679806348c113816684bb352460582271a85017e02d805904ba04d45fd404f809e22f402f8870858f30c499d8141026e306c1128c1c80bf16c418a404f8b1e447c208804f0fae017c02d8059058e0afc60f914118c10b1e16384110fae0afc09c814110e2016c6c78a9b06290b1e20887d7017e02bc02d8059058e1ffc15b933b187e30d661a81391b1d30fe05e80af03ce1ffc05f82c700b601640048017182230fc19e8f9904aa2fec09c825c987f21c452f8314917b005c00488bd0822017402c80af017e0b1c10b8c40917b017402c8411017e02bc16788710fae016c15f8315153630fc89888bc953702f405781ed265a079a3f6c33d22a51f6e270842a88232a6c02784110fb616c43f6441195361fb4642805f00b210441da8413015e030424c8c258c563de254dc8710c660c52458c1151d8d1f8e1a1827e8fbf1fb43ef84bd0fc5223e2cb8faa911708242b548878b864142441c34301320a1a43fc67b251121c602d8059002a00240908c2090d721ac26984c7116121ae44784bd11151f5e8d1886b11061f5c94788868fe317248ca47d78fe221ac3eb888290d721c425e886a8faf21c432d91a3018202fc96b887f0bae2a6c2cd87d69537171402f805b0b623b3c25a8dd88fe3196c3f84a9584a60cd247fc2d920b50cb6308832d210d238e19c83572466480236fc5b70b760a9c84346418b921902300c60105ca180c303903e8d7716f486346a583f615aa0b3c1671a411a8603e916a82cf33540b6816719791a2654d8fa71529162e28484aa8b0f33fc0b68e2c8b0b021403344479e4616da1e3c39907f60f1a205c5a90ad10c1632685bd1e4d0c0689a8b1509762c2a00dc01b22410bfe039807919950bde308829789f211bc1d141b186760cba045c45508621214352808a835701dc039807919e5068615f82bb11fd006e0d0801b0ad106962528b04834307ec2d68ca282530a5c29941278c22037625484a7004d006e01f81fb00b2425c78780b3210a18c417b8689134a049c01f8f0f016642143188407212e01640fd82f707f61a2407a8f851fd23f7406e81a100360c2c71783052542370c2c38d911b0a36f46588dc10d76068c350401b880e006c84b803f1e1e02cc84281a101ba049c318805903f60bdc1fd8f350d1202d40588fe91fba06940948e2f25fe12a49a3853a834b101c223412985de03d471792ff021206940d54127880e00fc78780b3210a0fec02c81fb212e0bdc31881270d123f742c58611095204a41858069007e3c3c2c38559080e3c546134129880e006c79a803f1e1e02cc02c81fb212e0bdc84281290362037417785e9026635420d8c03f1e1e02cc8428631212e016466f412980b200fc0fd909705ee3c3c05990850c621a244d28059007e07ec20383fb212e3c3c05990850c620bdc7c282ff221a1a2407a81b11fd23f741ea80dd06020424254858b0b921b7c0948c430266019c6948d690d4235b2094c133036212d409b81288603425c75b4129825234e217fc03f1e1e0d1c05990850c62101c84b805903f60bdc79a8fe9024e0c2c76682830caa0cfc9a042f785ba435a14bc53b0cf619c210ec27b0b75071e4ab895d097a25620d6c4bd099e273a0d5c5e91b0617a46da8d171b1e)) (q (ReplayFast.packedGroup 6 0x4b3401853818f8e16ea9bfc5c90b714dee84b9346a6ef0dac6eb412b86d604ac1885331921a26f4042898a98a73054629822518c14b3615f9330a4a309ac9669250a6bb4b34134426d857209b2962c5bf25892b965728ad109722b6a9a3c5d10b9e03225d7c59b175d4c7e2df85bd14310d7633e835d263d4d065b784d116b54cc615c8a08a62308f495bc4170b754276309909c849f48ac12792b7210d4c3e2d6915e9faf0afc7eb52ed8846142c282866722954b6e9d0856ea5b306b44ee89d309722722969c97912ce12e44b852c585722f42950c5bf0b7a287a4c0c5bf0b7a260294dc5c524fb16fc93e529398223c6a944cb9709722ea2938d2ed1fed49268048a3ca46b16ec2db85d1206d48ce317830b1f9219ca899d03f073616ea891d123226548be32b86550ab548ae12a8f430186031c2e881290ced489e0af81c1038619ca6e3c0c51b8d12763198dc321ae2f948b38fff13be171424e491b83aa246a908c47726a144c6898844a9ddf3bbc25e84cf15ad246e0e7891aa40319243258baca3b70ecc01351d7839e040a24ec49d265d474e04290b6a397100c2b051bf816602d42eb46918c921a428cac5bb1f4a16da768ced1232946f633f8642a35f15fc2dc51a38c96193457047978b8a1e5a863c4d7218d3b2601d819a9d5b3a8c73d82251cb535c621085ba98fb318c1ee8c6098f3021475643f598fa0fd41f583f118f1359687f9350981332846b88d64980f301c1128c0898fb31f41f683e7190d31f663e83f31d914656596847f169945fe791905d0b6d45ae09c8da2a2c73afc758843519fd457e791857d0b6d3e9615382549cf339e462a83dd18a539e61f183f31cf1362e6c593811f4a2d3a802d00520ba472224cc0ef09310c36154830c8eaf1d5c31a4db1964a36c45995159a7224e2a8abc1db2381454e92393311f3d01ee03f807b0509286e2638a1a85970b2c26984c714fd451e55984c715913e268c783b521a2123468c839f1f1210328a0c6330b6540868789021050d44c61cf840c834b4b640d25125917a15ba88fc2bf1f6d281e0e88a06a21b0ae450151039106013c3fa4a4b94962a82776c1cf1dd93c9e06d8f2680b3070402c50ef873a3c7220fc50b083d3a8633d8ea085ff01d417f50ed8c2e45fa875c64d2589384670885b8a1d319247c74c8580f63212649c07f19251a660d486989fff3a145c64f2788ae3ffa63dc64d1e4d2b9e7008ae68873170421c4c5998b231ea618d23318613bb60ea892a87af3ac475c83d71d7d38067008eed09b2289a767cecf099e46f286bc4d709962b22293c60b0a4d14e629c84c709a62df2864c7830e321e0434782bb21924cba86ac2bb1f6d06960d28b02a19f18b409350c789962d4a857c9830576269a485c5970b46242a724c995099e475a0abc157215e14143078e48a15f055c2834ec39d8609fa853c0e5237d41fe30d8660a0fb047c0335079898e270283bc0c3244d401e30f861d151d387670e90070cdd415e1d98568a07f16e42dd85cf08553dee8458f7a84fb0ed49a1827d1a3140be8118f71042e12ac792501f8c5e3e2c851500f8586079419f838e9fc70114024819e8b2316441cc92129fbf42141884f458a221a0c7a243c5878a16e27ecc5a31fab135c26589c09f4f03fc5634f7f804a3dfa7ccc0f906213dfe0118ef09ef7088c14e827e9e2f02cc06384989bb3168c0d6c1ad1bb1292e525834d14b53bc684b8595117a15a22cec59d1de2130c78b459d899e12f45cd859d139d3cd61118c5d21c13c5e5c3859d13893bc65bc859d13813bbe56484c315993b7e1fd801b0b213b3e8d789629d9b07049c94ec3a37e0a0a75dd121261615c275bc1ff0ad53a86317836b0a5a19ca742c4d709962de26e0c10b1b821fb271bc5090cb1329665283be9c5f2b1c99284149bcf02c47bd4dd99382130c4e24dd786d203226e7c36106c603226e6c399242124de49b851f1271371626b84cb14fd370e265937a89bb132c26e8b9e9b83415c8674dbda14611dc7444db7894a4b226dac5c126fd104628484108e273e743898fb6892f19ec24b4db18b7a4c426d6c2d9067a481c1b28d9fa16a0c426cdc20923b5063e289818e9b23128c8538f9e9b1f143c2b04d8ba702146c28f8b3e9b0b0264289819a8b9b172c2e680c89b07172c881846d0b6d35b631790a3269a1f0a6b4d0eb09d5354615f89b2892f125c3374d49857e38e269fc6750376371a69ec6550ce134e605a80c503cd017602e819c9a5319cc78b86709a471c4c6324d218b8643f268fc627092e472268ec42326f9345e3a791cb11051fd61a187f49a0f3f8c13f4593a16a48aa293c60f0b25027604e862f2386428c7ef852d02b90276293809c905b14444164009801241fa350c0090d41049e004812681bb002406e48e38012238a24bc009092d337e0048ec28fd700243f5497b801225ea66ac00922ad332e0049270997b00249244c7f801231fa0b0c00902c1324e0048c92997300246cf4cb180123dfa44bc009112d32be0049076990b00249ae4c7b801248d2621c0091d6d14de0048536987f00249874c318012474a161c0090585307e0049146983b00249494c1b80123f62608c00925a5300e0048d3c97f700248774a9b801248ba45ec00921ad22ee0048fd49157002483c489f801222ea44cc00920f9) (ReplayFast.packedGroup 6 0x35d2445c5951115492e4868085137948ce1d29210898f16642635211841215ba8d9c56f084648d25f3c5bf13e114ce2e1909889f313e4299484997ce21228d7c5c322961042847c5bf0b361714847515f8d1e49fa8a7c5bf211f423c93f51478c92192c5cc51298c2a185c531446d88da3352887c5bf121d43ce62d91ae877f088c93383bea1d70ecc1dd8c02a1b709ec22850c79456045c48e50c18a2e43aa0b0c33f02c105b60b68272994b170c8a543078c56329418350bf80420b6c91945938f32164a18ec14506393cde6de85332145122620e8f36841b02d420e8489041941e6311851f0d21108621085289e030b643c34bf3808a2fca3d2c7a508463dea1d4d079097a134c4d942cd859a3c041d4445384963bba202c0eb08a50ede202844c812f025c1db8d188f2f19243cb407f80fe4e5284ec6f30dfe375a815c2bf1381407e12587f4a0271734345500f9e3616dc2dd808f00113dee90885b69ecf02641a1851322061fd4441874f0336091c125901301f60b3c86090f308a505c67a5833d02e13d2e289833d0cb2054c9764eef8a1a4444027448f891e3db276fc41d08d63cda6f0cdaf0b72094c01341718a26108c8a58e6502ae05c26ebcf9f24a60c726e2cc1d04a630c26e1c0dd02864b726d8cff5275a436a6d6c423191d35b616f92ac9a0f08f42dd4cd985b2322265ec67b1d4218bc9a3866f21fa14ac6eb4c898f0e3d9c6444c858c921a1a60acdd1205210320c7c343031d04ae16e812a97bf192c93d4bdd815a403a5dbc4071dbd2dae1ad901e96bb35b48e1458f8c5e36b2027c04f0b1d0c061ea830095c7031c720425f84be1b82510c2db1979286e0718c849337093466c910e93330ae46da49598b9221fa35dc5ff0ed21bcc90d44c78b8a1aea03ec2b92739013e03e80810a0900de0278633006e4e642b7816720e900de4ac804f098e4e6404e82571fb214e416591351f461dec3c186f30e3226347ce8f9f1e963edc14582bf006d26368a384bd16d525ce1a1911892b3013c263856f273218c416c8bdf202d240e19e92048f8f16f451044c7809e4e642b586311fb2457c26385c926120b641b2841110b1131e50d93b2809f18cc0278c26893b3cbc004430b85b2367c19842a39a0e3dea045c0d30115013e027809d0c6615ac18585b30c5e15bc84b856b08060ec41dc83150ffe20b46018e91054644ca185c633009e02747ec830b093a07dc11e8be521ae370c7a58dc4861718cc027809d1fb245745d98be51b863ffc97285bf057617145e8404f92b20c2c481898d1fb2013c3e3864b0c9a3bbc3ff8aca809f02744ac830b12063f6430989730986187c26386350efa013c181c5bd16ad013e2b790970ad618bc33d87ff226636c412583b10772100c45e8c031946013c308810506060c424b9c5bd16a52566481830b1fb215bc4c683a5097a25643e3864b0c9a2b543ff8eee92b325643bd86350c3a16f45b149598de61d0c2de8a7323662562481c97317663f6404e86350ef23b743bd830b0c2626344818ad324962d72481c903222925ce7ec809d061612f44b9898da20e15ba4b9cbb30c6a1de476e877b0de626344b98a9326322b724c6c6490f8e26342de8b6313be2afa4c6c5bd15f5240e48185bd1331240e2de8af88f8f3eac30f861d151e25bc8a78b78861718cc1858c2686070c0c33bc2970b6d10462db82970ced0c2e050856f212e15ac04e86330c262f741ea839107720ec420182c918060c541858347277e18bc33d83650822184489987c7211616dc5db88d7060626042ac81cb1f1e266c4d58903134e4c544c6430b8c662f7404e8315212e15bc1dc83b118064efc3178ea100320c2a2a6cc1518a631221c8c56f080e15aa1c0c9a51bc1088616d8220849f15347e48306813b02743198c26813b3d14341856f212e15ac7ec8633013a093c883833f277a0e4471b82af15c640ac7428dc30b8a42742de90c6849f18cc2b7856b049e0e04815c5ad25bd0e0634186330b664edc8e58517070235968158e888703370c8b78e84849f027484b8fd90cae058485f409d9e8a15bc84b856b26264e6420191290702195c04e93bd1aca370c74280b522de40a428b8287070a156204ec56b0ade4c4c89483b127323d149df862f013a093c81f43818d060e0432c53bf9fb242fe3098dc325ca192485f8fa2a2531a0c71b850907030e048e54391867e0a1c8948390a77b1a0c1ad8e891b7a3a84807934682c30d6c3178160a7770ee41d88c1ca7734ebc3f853b78806155a9d8c7810d1e1dec39593b0a0f341e44d853b3a22a14e28a7c117229d059e1c685c90c5a4df40b390fea6b716f49ce524b8b7a42527b4cf692735279e2de85bf13cd491692584d9248940ae0ee81e526f52046211914b0a16323c9a88477018a2042708c33b049a38422bbc42322963234125802701ba40ac3d281070aed013e2ac85572252013c8a0c657050d441e9ad8bdf808e441a5eed1410ad52f0626980c0976f2f845ee8bc117be2edc9d98bec943716fc2de8a1b14154ed6211914b26a246fc235820ca767098406c53b18ec21e4c9d6c4172759341e845821f1a0d4ebe2be85550b6d4eb62e185b6a757193497d526da11649b29d0c21f078938de3418e36a7270c0c2db538b8b7216dc12a80c721fd4b362df85bd13ed04ae317812a8063))) (q (q (ReplayFast.packedGroup 6 0x43e416c815d1ee2085c215804d06324c4c2c7935082bb15bc9dd9074813b0ce41aa91c325f2194c36a82d921722d740ae8edb001a008c8118c43013a3f3c9a8842b088615ba04ed1c325f20ce41aa86530daa0574006838f21ea3c4416c90b91db6008c62187c304a64c4c8119101231a3d942b5856f0b660ed404e934f22ce019c92582b90f2a302a36ac6d522f9253e92b803691c7184c8ef8fa8912741548244891868219f4779488f8392227a446c62924411f8e2df927e8ed7187c00b46fd867a0d94902876b04a61bf23b5c3bb0add1bf692b8c1c89db170c32e85b7082e13b22f5c65123ba3eaa1bbd171067636b41269051191e35c46188a9b1ff2416c6558edb188506f68ae824d0ade38446469106802f29941bb801715de0d6c31781bd0dfa2ad42f588e28dfb005c57786fd0626396237ec1bd168226cc2cd801715de0ddc74485c3112605845078e9b0b7e457c37b45eb8672174a2eac11103a24c5a1e4d15d13350dde0de8b4524d6005c5778617168217141e485d506ee283c2df85eb0d020d0488c8d8b0d2117ae00b8aef0682297a1bbc5d507924cb400b8aef0baa1a041e48973037a2d045a286171b1644b43cd8377164e16f484a915d156917561e48b45002e2bbc0de8b41168645bc28b85d5141e16cc97085690ad64bdc0268eef1b1517560de8b410b2e34da1e4cb31129e06f45a08b450b8a185c06081171366166c8a78a0f07922d0c00b8f6515dd0f260de8b410b36005c577919925f22ad200bc3c9168a06f45a085d5002e2d0c30e85970c6a1dec3c086f30d1e4cbc50785b30ad608247ce883d1569005e6a889b30baa185c0de8b410182166c00b914f141d005e0de8b410b360f245a285d5002e253c2f58e39156919860e9811704cd17ae1e4883d1689005e30b80c124f64cb45938017167d17561e48b450c2e06f45a080c10b86175450785eb16861fe474345eb8b7e187444745d5a0a22ad42dc823d07922d140de8b41136617541a38e87168616cc9cd856b0ef6082485945d58dfa3fea1e4c1bd168217140de8b4107920d1c89589b287930f2455a82d90c2e03043c38a0f24fa06f45a0859b1365174e16c926d06150f260de926b05aa0d341e48f590cc208243cd87a10dfe1c648a98b211f6e253c11e82af04b21f8c50743c9837a17145a04309868e3c020dec631230a170c4498a65133216542bf85ab0e1a26cc5a186bb141e06f42de8b2722e217245a28fa31dc21dec1a386f31e022ad47ce82090ade43ac1d9831106124e8c17c8026837b46144cc85950b562d0c0de876b0efa3e8c2e48b448583185c84a41bda30a170c4cc8595136616ac5a18a650d76283c59e870d0afe18c42b98891111a17b42f582af057e0acc1608aef067e06f45a28ee10f3a06d422c86af1f0e1c2c391835107923e741048c53204215ba0ded1850b8629944cc8595136616ac5a186bb141e0afc577833f055e15fc31885d30baa428c1ad867d071e0c2c0de8881156a3b5463d4b3d8dee1bec34787830bda3e8c15782bf168a2bbc851833f06b619f4796838f0a963aa235dc5bf258a1aec93f4999a30a1724532863111262d144cc8a0f0ad64b842b489b3041208541d29017164e415c87592ed1662049c59e8d91156a310c084905a9b2304546c85017885a449c5a182d715de405c8078ab4a02f18c480b51278c623f641208ab5202f0b6480b4999968a26cc12b85bf14ca185c8c285c301820ae4105912716860b5c5778713156a0b6496a8b271332253c19e82d197a60b4477452d58c62415c2b483bb24264b542b552d19fb244528c2c4471cb34b445a14d3da40a0d9469e4447888e4612624ce5907e60f74624530583160d1297fc0e71e05454e38c86fb0e0e454a969ca6f1f3a2aea5a8cb5115ea0d3455c51b3a60a2942615c2150426009a403c62b0629147628e8f5a89bb3b3c96942ab89ba30aa146c2ab26720bac97f421b851a201a003c1f3000e089410d50f3976e432a45dc65505923ecc45d82848fe343cc3f84f4b9e96108c29491b2a6d7142c40893b4a3a3453c0578ee8a01f0afc3894e658f423b2a0abc33d0a1a108c73281571dfa403a792c5bb15c640da607c3b50ade463c9a885bb0b6e02d42438edf089a01146074e1d8b4a47426d8d36b0ee534563418ee49a27082463d488b8b7e3ba4445927c86ff185c1bf4ca38ef61de43a68edd1b611c362be905c81a30344386478da1164e84651445588aa10bc3c64329865222a260cd2671e4930160dd81bd23491e5609f879502723452600cd13180204cc60c4c019a26300460243a1874238729e4c4bf098a27129a3d1a51d0e14b49a34c75848e0a12639cc7307ba31d29e3d10d130a0aec4d4510d857e4432928c2b724a13f2e0638fcaa78b01bc33480e726514b760cf92dd03394afe95f80c30e7d4f0e8e2842aa7833e3c97853b780de23ee07588fa853f0a7c74353b3a4564e029cec3dd18c534ee69d8c3b0262365a8dec62b23794e5632a86530d6a06740db93229c7f11ac2eb4e3b9fb21e2a711d03d1f760a0a2efc5df1c7638fc2f18e22a62b2d9425d8b2c8443092411042a9855231747435313a1160aa419752eda5c2009c10a856a9cc316c473052e5842615ba60ac47518294b760db92be9e7f171431085171e7d4ab68b88576a4f719e477b52538846) (ReplayFast.packedGroup 6 0x386407380ed18a2397c01580591cda10c41fd808b05623fca02cc0e718a203b472f805918a639bc22c8d8b01960344242873b0d3a35443bb40d181da397c0738c5100e6015c6298e6f08b2362c06580b1086a16d47348e5d051603447c686e30d5243dc0d78da3204a37aa068c25b0516015c11f81f503e2390c65781a901a206bc0d98deb0202368a0d4c6970ace0e4a032c05900e6015c6298e6f08b2362c06581a904021a64354873900ca3e342428c51086210d40748e6d1cd2397c2f48d851ce5080602c8c531cde11646c5806518a203a472f828f0516399c72e82010e7a1cec391872d0b6a39b41cb843111a6117c20c84b71bd613846d1832b02c508066c58c531cde032c24284310b6a39b2032c061039632aa02cce7500b2397c07480ed00c9038e27090fe80cb02c4693405998a6178c737405381c2386406f8c72800739c400180591cda014c62880e91cbe0a441458d391ce9014e02c8e6d00a6397c0768e1900ca04ec6a5406580c202c4100405998a639bc22c80b100ca1cf439d86970e5a1a7402c8e5f01c603b40748ce71c3210c45dc8c0884031e6485540599b16314c737828f05220a2c7338e751cba080467380591cd20f341c983c718a101661ca8f0d09c2138c0b280591bd50e4e84090448403037c0708c511c3204ec85590031a9501966c58c531cde032c2428431085e339c73480e31cbe0a4420d400398a639bc738800319ce037c07180e118a2397c03285e30bd2014c73a8e731cda0f3422a8e6880cb31440288c531cde116406587391f021c6c855405398a639bc2f185e91cea0804739400398a639bc73884591b16032c03980031b46014c0d986a70d621ce43aa8485085a10c4736855509c212cc291400398a639bc7388459019602d405980ad00063864073839318a2397c02880651f021c6e85a8dea883717a473a83cd1ce501960158d8b18a639bc06586930e72019424285e3210210d473a83cd1cd10fee628802b00a2397c0398c531cde11646c580cb016610c404584851fe6095c12d873911ae39747c0872f206e37ac1958e66800701cc6298e6f1ce211640e583fb0e361a6400188ef1cda10c420d48ef80a231446298f23073e10042ac8e731e2a3f6447743fb9b16314c73780cb0e72121421a84311cd239b479183fb18e5362e6298e6f016a0f541f383dd1cd216a47354d639a96358c7364d858b6a39742b381f51c85358e0b281691bd603ec6b14d5184b634e62da8e5c995702c46554d2798a23864655d0ab02762d72639c14118a1314e0758c5101de050470c4c09a1562d763cc8d4a968b19e487c4b439ee2408c2554b418c5e3e2c8d245298b5614a259fc33d05b2054c3f68335068e08f49284b3d833a08f48cf4a638c46186c519494da5ca4b842d8925a910730140f6445386860a1c13f809308a5216e1b992950bdd025604a83bb08a1013e8db8c8b191a094c1dd804e8c6f322c19383b3255a0d122ebc0dd188517366458c8d0496417c1dd80dc8a5318ac8c3918f077643ac30881270d4a3af2210c6290c7d0e0e42d894d0222298a1acc9050222263a0efc4bd09a6005a094c89f001204a20c7d37b0bad01761ac838e803f0d0c00f874f1b0a03ec02e401f803e01741c189a50a260d0c32c818f0ad218dc613418f803e01744d28383076a18ac83a405d80ba45c484b8c2b203e009a02ec3b30841007e1c1818f0686144c04c819d036e425c1c191710cb2457400f81df0d0a15dc02e88a9021218bc3084383a12e144c1a18659003e02649b2855303ee437412381da83bf0d0c2898099033a425c0ef8109020e47a20c7c01f004600441d9924d03da030c090818e83bf007c6159102803f144c79680990686196484b85290ad6007c94c838303be076486c82470192107486e8e3f0b6d14a68b89097068614a43a78d8501f617343fa856f0496476a2e6d0970ace108461545298a260e0c0ef81d9110643642b382470a5232c47a9401fa31e425c04c85130686415c2b592990706077c0ec90d90b9a404c00f924e86ef45741bb4b31a6321bc47a78f9320624c4481c4b2782864422577d0cd1d852ad63009233070d29960a988fe9337185c32685bd23e63e3c3288f930396266a507c3470ce619c428b85c31eba0dc42f748578ca60d0c04693551a4d203642b810b1f3e1bc43798f930e2220347fd48578a2602641a1874f033a072c42b49b3883e4ab2300c6150c01266e37d8dd68d23146c7a693ad0d21266611e92b709d51b56105820e8b9b425c2e6437b9ee215ba04fc09f0cfe155c28885591eca18ac69c91cf0c7e16ac2eb409f8cfe155c284850f0a22195c2ac81cb1b32189c8d28c051e16447477f870d068e0dec7cb91b505d2047c69c88810c22499c1d193b3050e159c63b86d5018244a41ba8f8f0e2216f435f894b1652027c7b58ab08dab2bac5288aed0daa24fa221c44318e525ce5998a67022e25423cac9bd14f6082c50f46d5822e30222c7c4fd254d13de8bb848d24e113d652d82bb13dd110e1f983e31d810d5686389f08633077c064415d9fc6085a0acc2b91dd1027604e83391eca19643418c26813b4be404e92cf16ba470c27b815909ea194c1aa833905b221642db9351237e3f3c6ca838e813b0ce41aa91c325f2194c3e1825305b242e47b2809d1e8a05fc1c78fcf0ca6)) (q (ReplayFast.packedGroup 6 0x43c4037930b0809117615c820b0ac6486a22ac08b097e2b5a224c4d5011510d608b808a886717142cb9216861b0c54186400381a6000a210cda91241106e7d2938a883347ac1b282d9190604145a044018cfa446a1ffc2bf26950fee2d586291ef10fa62d58420879b192c39943c78a1e411a1e1d0cd1fc10ebe2b58395205d0eb6313867b0c7d0d568a98650842f27c451583550c01002e00e800b2176085a1d5c1170c010e761c18c16872f2e0c26a8b48872b413c2b5439384522fda1aecce519d6089c5ff430ba26a14e41a6898c8607422c8f142b18b821a1a148cf711f8a3dda145c1451661096e4fe8a3f069a282211fd34f20f9068e27f8eda813719f42e4835d013618b40d142018c664b6c01b41f5a2e600da0f4cc8f042608541708429004d075e7a58c8a8373128c65141b393ce44520d7c4911ed906a628f84a524324eb4272416782ce15a20d1d37f2612395462d9087206e44f4293417f811612fc546416b8a260d0c04c8b3d0fe904ce30e87570af50406287919a81172a0c0458a27138a185c0808b0702662b34326816b057e205477c89630b7a20345ab416b82fe05ac5c3417f815618ac0998acd02022c1c1a68b8b0cf20d1c638416b815618ac0998acd02022c1c1a68b8b0cf20d1c33885c30116289c4e282bf0b3638e44b18ef716ae16f40b4c76d227104ce0998b8702022c1c4e28169068e0d948958b8a82d3022c7808a268267022c513833b05b2040405588b910b2461c993839d041204cc615827502123cc20a3d30b224215ba099cb070266051c32080aa828f02ac09989c50116289c45c8b8b028e169459a91870426463c45e8a83201e0b84566414782662a0c5c589c5057e02ac314808b144e22e48078acd05b216ac1098215024e14c458e8ea4826704cc5c380ab0cf22e2c4e28681160e022c513912b068e0d347808acc82672e1c4e280ab02022c1c099908b210a07ec8f782a9159a4d7c5c54133950602ac3158b07170e27140458a27057e04cc5c58147159a31ec71c85bd12c63bdc5ab414786ca0c2a099c9c5057e02ac315871322562b341a3830a82033d94055ca8317123f640558b0702022b3432681330b86051c5c585c9170e18747d585bd16ae18d43bd86f31f3a082496d4147869a38ea099cb8901562c1c0808acd02662e2c541862f028e00dc1818d12828f16dc20b85b9047a022c51388b9003e452c6d7917112c62dfc60181450c2240e424f8dda82673f640808acd069a445471d8fa30f061c642ee41018116289c41e8f01171603461a388871c7502ae0458a2701564be456640ab8c9a2e247ec80ab170e187431a8fab0ef616f43798b5725b64e9c54140ab8116289c5c48fd9015616f45ab9345003e2e2c4b18a8302224662055c64d1fb23eac30f8b76811702ac583809d01162b32055c9c50156022c566836f04ae0b2406881010c92192c5c58b7f06ca3a1c90585c323ae258a080c25706de022c56680ab05760b240688a8301ef16fc30b820b23a103d612b85b117d215ac8a790230b86324c2dc40d18c560b6445c85950b4a166c59a8b870ad615a4879885920463dc47d88c9f150612ac60b88b7189902ae2df8b891fb2022c56682d9222a2e2c317836505761844055864b0bf22dfc8d78bd081572e247ec8a830c263eac32885ff0df6486c4e2408b8b7e2a0c63d820b138901a61fc8f7280cb143c01b40598c06486a029c67d203100e605982a126ad00d62708534800b12c400b400180a6386401a80051cde014c70c80010a9e39c40348e6900b210241ff8e731cd623d4390871d1e663f746a583ad1c8500060298e1900023ccc6a54001800a39bc0348e6900a638640008133095a368c0dc8f1300ca194c289850d02fe37ac01c8e6d1e2e32c201cc03919ce10cc5aa8d8109c64d047388f210c85019608580531c3204cc6d18f13000206e48978039216a067201cc0531c323fa401c4005800a3fa400280531c3200e601c8fe71a9500160028e6900a638640008041006b00d46284005800200141ea83e900de3142002c00518a2014c70c8035827e352c775916a800b339c21a803500ca002c01f803d1c86352c055808b1cbe393c22486cd0d3e00141d5408b886a00d40298e190116034438f84ad075d034621a80d300a6386434f873d1e1a12140b2816b0a7a07a46f540ab800201bc2008c291cd5022e22d84591cea307c73840538002050462880531b4604bc7948d4a80cb0004787405380a604f46a54059800201ba029c14118a200043ae4039827e3142001c43525963c32000c00118a202c48b5813f16b900066298e6f000239ac0748e5f0bc617a473a8e7308021c32000c0df19ce01cc0738e1901d2397c0018c531cde032c01c8e69000210b42188e6d07364ccc2c784e11bd605a40d18053028e03d407b8fc91b45014e22b80570a8a1ae435b80ab0d920ad40eb400198a639bc22b80e71c32037c67380031b1602c4793873d0e761c8c396869d1772352c0298001078612d43cc8da280a7037c67380e71c322ee46a580cb01620224029816502d213848808dea8073039c70c80df19ce314c73780cb086a00d4793873d0e761c8c38f869d187a00e40448da31a9605946e54053819602c45dc808908ba358a001cc531cde39c429f8c531cde39c422c8d8b000639ac0298ce700ca) (ReplayFast.packedGroup 6 0x1d403b8a65025e060c1de8df71c0a09ec13b82a525de114a1dec07500ee11fc457884d20ca1c1c3d08ecb1145060e04c818308fe0646457834d1099060e1a1807500f201dc7048df704ee16d488c8dfb1c1e17846ff863d1c1906066dc9083203504be03a807710ce211c2de8b6d1041024e04680930132229c2de8a650a1a23dc097864910fa01c403a807708aa419438387a113be0c8c21485d700ea01dc1258bcb0ca104be43e807100ea01e45e785070a0a12a4253851712424e2422a408d832204bc0a6808d012616dc2dd824b00123bba097c191030619e40bd81810132095c03a807900e601dc1de8163025e0ff439885f710ce22bc204c84d114a3d4483243fd80ea01dc7c983fd10ee23a4832885487fb3e4c7a7807500f201dc82c84eb209a2182097c0a3014a029c054807500f221f445388f711be11542de81f917ae2f240978bc4877b0644647439f80ea01e403988e911b217dc8218fbe8323060c33c819104f607da0c8c093013215bc2b5839b0b620ef20c1c1871de905f699683391496212c96b85110cfe297c1cf848b02fa156c0c881830386409460084091b3214ec27e93508323144433f855b067a4b5c1fe8191007641bc0068fc918010ff6191807500e601dc66082ff18b616d465f8cd30af215d466483fd19a105f624580710a22297c33f807500e601dc2a7818d02fa076c68f8ccf19820bfc152829b0b6a331c6618cd30cba206c15d8888873f297c19e83230a2219fc03a807300ee4ca42ab939103c206340be8cc105fe002462d8cd3197e15e41cf8cc89497292c33f884b218a0784288848d272245dc96b832300ea01cc03b8a5f21f206340be93051e363304033846f0012227c08a8e8719a617144614a4b8cfe20843fb90f91495212e42588210fee297c19e8a4b903a292c417484b9096297a4dac07300ee1c72425c33d136a045438084d5109526d619e89b49497193430a89ef80e601dc38e85bf1dcd26d603a8077100a21447ab874b84161f8219ccf65107e292c3e4807500e61d2c19c885d22b61c1436289ee8e97292c3e489b500ea01e40398e3711ca22fc818874b2091296e824883e94973d144da4a27a06222fa503d15b107d1c06380915a938b36b429349b5936a3d944e249efa09222fa4e2c8d5097222fa2bfc57f18b926d67b288f29363082c3f448d391a605fa4aec95d15fe074c5b74995a24634ea4b1cc491cf20894113939d0a9924ae012824b123524860138a9b2691246e2dc93970b7524060bf8eed03a224821cec39d0d991d8e3288f550df60b5417389a3041627f20d6d10b035a1aec91d44b5809a00fc206439382ae054c764438b996e12d4685435d86ba0e2c5fa822f19c10e2e11a839280df143c1c5806e87eb1d8c7b983f491eb192484748f189a229fa44cd1490fc51fae44c87ea91df18bc76243df985e38241ef8e06893b18bc19d920706ca48148da81c3093a19c2469cf9f08a919a633480ef1801097612e8c07046208ac6a0457d8afa40048e448b99ca6398c1148eac853f0a8414f48878d9a0ae494148399236281c4884825822a180240acf9d08a920362dc83c5237e2bba3fac47f0b7a18548208ef90d1e283a3d1c67f0b6218fc40386468b9b007c2e647998c2611fc95185f90f451dde2ff876d9fb218d23aec2bf26b51d5e41e83768eab3d1c3be82e30bfe42b239ec20b18f50c0e32a833d236a0d948f584190abe0c0a39dc617202231ec32882af04121c1c918827e8893136c224435986b2044c08a89008e73012c99b430986120dd2396c2af1f6d13de2888ef4871716c48a2838b1fba13da1abc67d06ad149e84b8526812b144c04a44f7a5ae13da391d0f327310836287820c8e371a0c38d468b81fa3ad2305c62f1a79055e0ab81708653070419445cb8b961a2a208c60b0821101e203902080fb16f403e4721a772315a21ec5c108791c7e175926c8e3b16fc5e6471b81622f72371c1170946051496488f11a9d098e130826323fd0eb62d583ac8d9b26c4364c4bf002d1ae62dc823d1da51ade2de85ea83d30b640f4916c8bd7184c2f546b1875226d2353caf50576285234fc5bf18f51a662df85bd142a007c5964697867a0cba340c117070e180410483a50ae115ee30b86870c023d1c1d2926105cd13d630b87270416460a1e4cfd91f450586189816086af0cfc1ab83c8887705146ed906483ff0b4c30840f58d0210ec52d81ff153a2a842e284f50c42487452586490af629a491c8a9f13de2654164859b01e91a062bd8a6924724a3c54f457b89922a3221dd2391eca2a7a0ffc1ff2472190454f41ff8d02296c550864924722a7c31489ef0b5615a42b58d83074a08240ff918f14ee022c2e08615208210ec0cb892b1da608f42dd90ff17a6265459f8a4a83ff29a42bd89ef0d02296c15d9239153e16ac55086490c5220e44ca8d830ad615a4164902303fe3dc45f48c9f249e170c8a74681a4722a7c1899239153e3c1c412462d8b2e17a631a877b0f021b9c347809b9da602bc99740538b9218b4029809a88773274988843a8b1f0ec4865457b8b4a26522b1c4bf011514fe20f857683f3192c32887072712444c832852103f23672166c6550ca60b3229ac6170b7e1e3a293c1e90379148e2df8848890b323492985671f8e438a22fd05725d910167e5900a80df))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c289814d2786032469582ff01be0384617813b1bc905360a7800d016a264487d819481b318ac2e94047811a024c02280a9008e18ac097807900e6036417f832b1c2e340c66e814986e20b2467c40d9934a4072023c09305b218ac05491c523d62694255404581260b64054808d067a01cc03b8335235a0cbc02282f1008e1b3c70b8cad026e335a023c093067a0b64197808d015201c40398077008e3dc42dc85bb123611c49d48dcf2242023c5fc813f00cd011e049833d05b20cbc04680a9008a0bbc19a814f0c5601c46b68047004e47142dd404781260cf416c832f011a02a402282f1235a18ac0398077008e019c65680d9264604c45fc40d983564b1c9e184710b71011616c833d066a240c03c807300ee39fc6768dbb02f63a0c02280d9008f011c2b740d980ee392c03c8e7f00e633b406c8149101e26c40bf404580ee01e473f807319da011406c814911ee060446f40a981260cf4054809302a602340ab812f067a18ac16c87ed029a0cd41a3836305de094c45b876f02b2060c3e787d10fd21f743f9861703aa1704874418380e6060c31e9118830731040c1835c82b3143419e93230725053616c833d00e201d403c80730a1a22540a9836306c237f46628335084e220412991c1024d04be04687fd012601dc41087d90c2e082c09788770c9616fc0ac412f8c2e0b649058157116e2224433810b0c92460c1584093829a024c046807500ee06140979065069a1bfc38883731dae063415b81d5101d06367af87e8825f01d403b812f1035061604684550ff601cc03b881d0faa075415b820b26ba3ee20c1c29b1f85053604687fd108e01d403b814c82c701dc373871c82a3082c3ec41498a863a02097c843188e1fca06cc44120dd024e049924101b204bc8d291c9223a16d41b58071019201d403b81bf1be2220406f82f1185904be06c8093011a01d403b812f037e05240a88ddd01c245ec65c415180ee01d46f9807500ee0b246f783710ffa0ae43ec414d904216fc5b6414981260234097866d0b7104be92086270b6a3a1c0e484f91b0d03660498627011a03642da91c91d0e44dc6c340d981260364653862700e601dc8d281c11b4e33b4053c2e90c21024e33c808d0126029c2db807900ea01dc6fa808d025e3d0c0fe8de918b637b433c80930cda382c0c687a91bca37e411285410fd104be04680930cf201d403c80771d0e04bc6fa8e0318b63e946f681fd031a1ea46f48de51bf208941b887d8825f023404980d98cf2029e0c281870cb1024e31382ff0126469427d86de812719e4313807300f201dc67982ff1e86361c10291371a1e44ec67e83a105e234241648cb5096e33e488687e4811b0234049915d025e036417f80a7234a47248168329021211ca053c149011a036417f807300f201dc679915d014e340c7198c7e814f01e406c8073011a029c688809322ba04bc0a68d0e814f0234039807901b2457417f8ecd1a06024c0b18cb5025e343c25980a68293024c8ae808d01b204bc3d6807300f2031c17f8163196a343c8d08d03029211d40c98d08829301e40398d0f029a344206cd15d0126036406380c5248211c41b681491152369c8f440d9825e4574049808d01b206fc0a881830c4e49ec8d283292785060e1a181bf030601cc03b8ecd19de06dc86c8fb3032106de03b8073037e058c6568cf50aaa15940c9c4b7014d06467b7802301f61cfc3a7842a83070a841414151811a06fc097915d068647240a88fbd05050546039808d00ee33dc09791c919ea4574049814d19dd0366315812f22ba024c2da91c901b240f40a488a91b4e18420a4c12f23924574049808d00ea01cc6678cd3029a331a06cc12f22ba16d48e4808d068601d403981510a264b9c0a48ccf19a60674663865d021603620a4c3431b5e0fdc0468071036e05246c6802700923d9a0a8c12f23924574049808d00e6155421593c3004605440b1902d0306029c1c580a700e6053468684b71975060e0398d051a0232cc25b88cb11b2146c4624151825e47248ae8093011a01d40398ccf19a6053466382e91989053632e80a711ee1464474412f8126023403a807300ee04bc0e181c905fe33042da8e870a6104be049915d011a4aa479082ff115213ec308409394ca024a06cc8610e02210a049c01f0686024c054c6792231024e286808d068601d40398077025e02a4049819b19824b9c663819105fe01d4039847f084e126466640a980ea01dc45388f708aa022c2de864920ca185436b40938126379c2868151011a01c405483db085203641258027029a0124025856e829b10a4038850d1dea30ac42b40d986860a141418fb125b902a61a1808d029a388c286807900e613fc6818d0f014e164c03c8073096632d2053c87311b20d34429409382a20534286808d068607b40cf8fb1050e31d4167408d812619e404680990686095c03a8079129a3bd40c681930c823cd4053827b0ade15ac2d88407092a41b47b98c2f07be38246f680d91bd1029e03a80771bba04f469240a5a2b6210a051c84722b62082049c09904ae028c05280a7015201d403c807701260e7c0c183bd10fa229c46f84550b7a41940fc87050bea40d21dec07500f201cc03b83fd0e6217dc2048866873f23dc1cf88ae8307023447f41818a3e232a049c08d0132143404981810132) (ReplayFast.packedGroup 6 0x4be3a686ff10a2456c0524101a0622152052c07500f2029206fc24d0eae2032068d0490f6102a63fb880522b6412481887fb0f56055c40540a38c262f043994099808e1dec373807300ee028c3e880a901321fda054c04500e202a442193bd247502a63bd87791dba1d34395804500e201d403c8073015205fc2fb90591056173441940a9867e01147ec86831dca419c41540a38ef6027437f915b0dce1f5405487fb0b7e082c05140a98dfe456c39586bf00ea01cc05487b120922142054c01f1e8a21348308454814701cc03b826c808f208405187fd0b7e01cc03b80470ef61b9c0a882708147028c022883d1e02034444440a3808e1dec37f80a2808f01147ec86350c3e21ca022c0450672011c43640998b7e0ae413740478672011425f8872808b011c04c87f701320114023807500e6073c088816f0d8a1c5c72287ce814b20cc818882e81330114039807705761c740cb8715109d024e7b08fb6808b011c022833900e601dc3d587b30f6e18543d780930f4e082c64d860313dd024e02283390f66011c3d582b70f4d023633c849c808f01d403c80990d7a3d3c7c98093008e0234419915b107a215204cc099008a0ce403a80730f6602a44104099808a01d40398099039e05ca04cc7b7097e1eea049d03109d612944594047811a011403a807900e6011c47487cb118640c43a986c70261011e04980470132023404588df00ea01e403990310ea61b1c824817e808f0264046833900ea01e4039804710ee029481887530d8e412441040a5867221b2023c099011a44fc02381011166011c080807500f201dc30a903109461d4c7a7843b0d8e02948f980de808f011c33f808d00ea01cc45a812f0a1e22942de8e31106504be046904710aa20cc08b8700820301d403c84a500e6073c6b440df808e01d4039810101be412441540df808e040445040a58676214a04cc08d008a1ef405287510131029603a807920d21eea04cc04506721ecc38286f90e2e026416c8f0119121ebc1a3820925820dd2049c08d008a0ce403a807901261ecc3e587bd20b21d4c38c870701320b643c383471ebd024e19c808d00ea01e4039809311d222240e98d69094a2362049c08d0672024c81986bd0d8a1c5c1fe81d30611024e046833900ea01e4039882110ee41643a986c70151023604980df011a23dc46184b911b10236052809310c20cec046804681bf02943ff80df107a115206fc0a5025e011c33c833b208e481c27891b4814b024c02280a50f961ffc3e087b7008a12e43dd40a581be01d403980a50ffe05fc0a6808a814b024c03a80731186029438286c50263412442140a58126029206fc0df20661af47c9915b105e12e441840df808a0ce403a807301be1eca049c339012604c42628872829b224c8ad413180ea01dc049813120661af47c990650d861cd432d8047008a01c403c80730bee052429488108293149c4264131938a011404987b101321eec3838e64825f214c25c88508127011c022833900ea01cc04987b310fa19fc2849047108e037e410915b0e0a1b14054d04910d9024e4e2804500ea01cc04987b1103a073c088816f0d8a1c5c72287d48127011403a807300ee419438286c5012602a43e09049011502a603a807720ca1c1c3d089df0646011c02292d727061eec311831f0b86111a049c07500ee419438387a113be0c8c37f87110e061cd41a6804701524b5c41888270c46024c18f8ca5105502a63bf87e88133011419c807500ee1ec483287b2812701e40398324811b14248cd4047811a0ce444280450f9201cc03b8047102e16fc38e86ed032e1b1481988f30ffe23f445f86492081011e0468339110a01140388093008e27142de885d115a281c20f92ad0dfe23f495887ee808f023403c8073008e1b0c35e86c70e6a3e4c3288a070c92217447e8dad0ffe22b42fb88f2808f01143e4807500e6011a049c617107d023647288bf008a1f2403a807314b601d403c86bd1e9e289a023ca5b117d0116022807900ea024c3728f4f008e289c47240478126065c022808d102e011c3ff88fd0c9216fc82088be812701140468817067226d4442408da2ba01140238339110a01e4039885d140e1c143a8808d11ca1ffc47e834d012622b404c84232296340c76682fe812701145038f930c9a22fc30a91f2811b011403a8079144d011e02288f3107e023447280930ea61c1c023915b10b9011e022804722ba205a049c0751f7e2352046c045008e205c0468a6510b9023619c8045110a20fc30b8047102e01d403b864d22b61c047ab86ff1f26042c10487111a2e47cc4564047808a20fc022804711ca192c19c88850c2e27ba023c04500ea01dc41f804710ba3d5c10587ee808f011441f8617067222140b8920b0fda22b447e83470b8219248f687ee808b0ce40be80a9012618ac16c80df008a47148c04045808a024c098832b0296011c097808d00f201cc0a680671a06052466e9323027e2ff20a4c07900e605220a6c045012604c4195804704a204bc046833d00f2061c0bd8659059a05347538e2906e23a3a0a6c63d1ae904c6023809305b201d403c887b029a34ac17f8dfd05e23fa46c48131185d053606f809305b218ac8e280a92301037e0238093008a094416c862b0152023419e8071001a008c6e28363029e01c403a8079246e)) (q (ReplayFast.packedGroup 6 0x1ac416a85a3215a1f343bd810b0de61bfc1718209006e05ac4b941c3816602d45fd406580ca02740e1845503db133c56541c3830201940e181f504123e7463d86fb0b7a1e0c0c690ad1c3e3a7c267918f16a9070e05e8065813a0cfc0c0831b03da2adc7968d1500ca08240e141ed86360cfc7a28d1503ea08240e1899f12722b2c2d18162838731ec7ce85bd0df642c44dc41879e1200da0a6c185019605340c34191813a2b820a6c17b03022d244738f6306ae468c0a6939925b62da405493bd175105365c1814d04fa4a220a6c35715c208240a64187819605ec5a4818503022c6c4ed818704120afc5c1819116d216f463d883d15c106464738757003e09f457089770cc22ea20c3c1871706045c4bb810f1ece2da47b181bd26ca468c0548ba8830f061c2de939925b62da20c3d091037a2b820c2c0cb030205ec0c2818716922c6c0c88a3b057616fc7b185b9047a070c0e6859501ee276a0e6c56b04123ba20e4c2bb1115064651d8b1b0b7e170c0c885bb03921da499785950ad2204c9d241c99ec61bcc39986032436276a0c8ca3b047a06440e1c60324c606ae64c8ed2832328ec11e85c305763d8c4454187819606140d581810b7e06440bd816f030e1ac42d1820b0d761d542e186e90385061e7ec816f0b7e061c01b8209039217e42f541c9806e08242df863517a21dec2e186e7038709ac11e860a830f061c8c785bf1d3e18d45e885e90ef6170c4d586e70c16070611e86d48357032c0c28181142228147ec816f130e06ac8c78a3927361dec3c087830de61b6c38c81f51c8a06fe10481b785ce04ee09d823a835728742de87991c3e28dc3468bd1032719ec7e8419182f606040c8819303ea28ec57085bf24c631ea0c9c209032628ec5708b1b1f3a1bdc0cb868f1da608f44ed85b926fe170c5c6859b265d064e10481930b7a16fc50e89fb231e3e744c38f691471064e104819318f627ea0c9c2091a262ab44cf85a30bd2187c56a4191942206040bd8b490b7e0304358820b11c50616065818102f606140608b49142216fc04e8ab705aa06444a89369166506464488d13006d06160c280ca831b275c26789c2830b027474485c3030a3f640c6899f0d7627ea0c6ce890b863f640d6831b0eda1dec3798f9d030f08240fa41859476276c74485c3013a2b8474d86f70d1e014c5c681838b361f8a0c0ca8b097e2a020bec4cb151505ee94780be82e712fc5c941718cf2189c33990bf0552093a0b7d28124e62812065c16f175a18ac0658b4b0b623de45c284d1175505be5c284bd1731058e08b84cf05ce387c84640cb970a12ec5cc40578b7e074c95e402987aa1b42001c8c902c6039c71680e91d2603ac75f80cb21e233fc75c805708ae01b489090e5261600a472b8d611d62458c1eb82610b0e1b3400182b30399058e356936f0ae105662b591250b65054623385b2829b0c145b4414984120802098cb75025e1314045412f8c5604062d88f7881eb075404540dd874a4bf2068cc7b0582427c3b482330bdd02a623f85bd0ade15ac1d2859511d64eb484f40a585a61a5a03bc10b02d501d61d2856e80e7185432840718572474202ac59524f9014653d892f010a27c2023c05500a208e2022c045008e01d438887690ef63f643b6861d064601c412b80a501520dcc1a3895900e60de494580f480e7029402280750ef6011c3b6861d064601c438880a906e60d1c4ac85ff00e601dc64d820b0fd2133c3f040a9808e0aec03840a5808a01d43bd80a880e3011403a877b0eda187c1e480a511b2011403a877b0eda1874191861900e24dfc9be824b01a216b4510918f072a360c86793c281a3011403a877b0eda1dac02280750ef6011c3b6861d0646172430f871101a221fc1a3877f0fc9034602280750ef613643b6861f1195029602280750ef603743b64075814a01d402280d1107a02a61e480a90ed9034603a86ff008a1db430f883122b6214a052c6e7008e01cc03b80d1014a20143a5882e814b08240228037014a04c206ec61f1011034638e80750de601143fb877705c502a630f88d88133107476f85b680f3149c8b640758dfe026405480d1114204bc4288dad01a2026405487830e3222d4417874d0de601d403c80dd04120b8c30384ea81a31de476e809901a103760238cd90201034603c80750e9a40c405486ff008a01c40a4801f22e203740de810101a214fc2e68842829320ac452915b0291037600f8213042a01c43ab8101083e15dc06e8c8b21d621643d240a9815208240a880a502990546373804700e601dc4028269056e1f820a6c80302631fdc03c80750e9a40c440586ff0d7e01cc8ad90490ff6055c3d540a98e9a1bfc35f804500ea01e40398037015202960398163008d02663c18719008a10b409880a5006e01e403a874d20621bfc37986e70d7e011c03982090132202c3fb915b20920b9c3fd8dc10f550296216814d041202920a6c03700890296216814d0e9a1bfc023807100ea01dc0528215042607a406e881d20ca210c190862f03fd05360228fd90de60b8c30186b6826310b437f86e7008a01c401b820901322014417915b03d2214204cc07300ee4dca023c04501321db4022861d0646186c30f8047268a2362097d15b105d034637f86bf00ea01cc8ad80d082031d3437f807500f20294097915b0201) (ReplayFast.packedGroup 6 0xcfc1368b9b1c6e2e5432589d10b463fac01b82090d6e2d8a18dc2bd151d09b61368b8c859b0a2c5ca42bd8b7e0acc10589d0851f0b6403c414986760b6431580d9262640ea099c0d125d62c2a068c0d116124bc496b83390115034606885c30b8a2c3452a8133140205245858e8706ca269c1958aa8829304cc50085bf01a229542e18fd90c3a0b3401b914b0fae2c12099c0d10b8a2c3452a8573107a2aa40998b0b03fa1dec37981491f3904ce06885c506ae2c32068c9a7057a2aa41478b0b02662c3432480d1184a16c497a40d194aa022c0688af92752112457642bd82662c3415e8a01134e4e1c47a4309867a466a15ec2d9051e2c2c315886f06350a3e0998b0d10d20c2471d8781068e1a3c1b5831705b20a3c3c38a00851f45bc0da85bf0866485414782bd08b209bc1a8436b82662aa45868fd914aa09041048573040104ce4378a55026616f42df8af91402007c8b8883d128214fc5548b0506ae2c2c0fe8779034a07fa099c357161618741ab8b0b026618140fe877b0de629542b991b904010d5e94792f082673f640998bd106ae07f43bd86f314aa269c1128f9d107a2aa21aec33d1b890d5e9428a0086731314581432b8b7e1cf2194c5ff05c6401a192cf0526e215c2191c3951f890c4e19e815324ba14348d5430b8b7e0c8a165cf7120460c4a110c2130441041618582d9059618c484b810525c60c6e19d824d1b26323c3ab8ddf278504161658105061602740fe87810d1e1dec3738fd9226a026c10583a88627121468d430b859604140fe877b0de60c2c01b820906250c2e165810503fa1e0c38c8633063641d41d4820b25c63fac89a877f068e2564185431b859604140fe877b0de60c4e7ce898c859707f43bd86130de607d4104810505c6180c39982cb1f3a463c84b81e90b7a2af425e8abe859707f43bd86f303ea082408282e305a6180c30988590e6616b41ca8631020a07f43bd86f303ea08247ce918f1fb235d41d78fc509fe4dfc2dc831b259a170c66d878a824f172416c836508222162082d23b020a16b4165410585960c4c09383470c623f6408282ef0b1a170c3c58cf0863716fc3e34127862633c418d812713ce4b42093c12706260c6c17fc1fd0ef61d343bc8edd05fe0c8e0fe877b1fb2184c39991150c96032a17fc5bd14e629d40d48a7c824f0bfc18d83130c6207f43c187190a120c8c87381271046207c422911f0fa5049e01b821305fe18c40938c030b1e0b2a191c2d91a6231640128126864307f43c1871913260afc7db8f0114910c7e7e3845086270e343ff86310626256218dd18f05950c4e165918f05f507f6189863303fa463c96f41fd86260c240fe8959071a1ffc3b6861905f717242db872105f64f0a189c76d0c3a3a120fec76d0c3a187c0fe8b9b04db133c5bc41fd861217243b686190c664dfc83a90d303ea463c2d6872321960f2c0fe826c86133f643b6861f1f462a4c1848fd91f4614e43b6861d0c3e2e8c46d81f5231e08245b381e90b7a31ec56e43099fb23e8c29c876d0c3e28d416b8a9285ff08548b8803685af0b340fa426f8e1609ba166c2090b7e0ace7ec829a83833f6435d87550b861ba40e0429b8bd617e43018f90808b01143974271808a1aaa137c0450d5d04162d685690c624e645db83b1212e0ee46018859020a327c7484105820a2694610426d882a425c2db83b91442049c2aa41c1838216e2135caf712aa04441728f9f05a6322455d426993ca4b4c12089f484c345e4111424fa37e38fc2358c811c8108e699d8c34840b14ac09440d18b7a185c23f80d083ff3e4c7a78145133240e20e8ca330c92192c3268603174a2e5c56d87ff173a07444b881d318ca1c44379921b13a5036e51980db0b7e185c328871918ca072c3ba8197057607fc2ca88130ad62d941048db503f231ec1bf827312e22e7456d810b010632520ffc2bb03fd036e02285bf0576404430b86510e3231940d387750d1e065c29a875111a2005c10285f324fa218c06d847b0b860a645b286a90b7216dc8a5869d047a105c5cb8ed3216e46ec8188b7a840b005c2d289d283ff03dc4e941d194660aec2df8b9d03a2055c5cb864b1522185c32887191f4107460e88617152107465ce8b6508fe28cc0fc864903a22e920fcc47f0b7e42643ba80a90b86065c10486b883a318bc1b282d9241618445cb84110c9614ca0c6c68f26b5061630b85a5090205ee15c933c82d7105c6ba416783a2073c58c40bd81960eb403280bd09922e5205ec065017a053626489cc817b01942cc83d50196401405e8063029a2a2c58782bf02ce05ac1648a2f0416051c63383d9188a159c62f416b951619e427b883d12d638e456a4167918e02f458780cb0cf2189c032816718c20b247e587eb09ee30e40e7896a82cf0f542c4936d00de3a7423e8b5e829b132403240bd81960b5c189835b02e101960658185029a20f40b3818100ca007c0b580bc80cb0604032816702f63d8c0c680c115e22d1c3588b29057e168c8f3418d806e08240c68fd90eda1dec3c086f30d1e3e7422a8aad133e1d74560418d83f23a7a0b5c18d02d63a7c8c781f98b5a1f7a0c6c5a3031905ae0fa820902c5059e0bd8181063619ec41e816b09ee07d413e82090636058c2ca85a30b2e059c4ec41638c6a1dec3798f9d1272058c565416b956e))) (q (q (ReplayFast.packedGroup 6 0x13c10483871671013e02785bf1429028e53680a312a60c3450a8b39022e16fc060909120e62ae40cb830d142a29b43e1823d0daa1b32186c30d013a2ae2186c30d169a29b405189530c2e030459c93191e8e418c7f58b2c864716f468980a8861b131400b42fda6322ce2051cf4520e9013e44d85bd0eae2cb2026c0a303fa1e0c38c877b0de60134082862f0402082417e8f9d05660b8c1698611061a0c8c045832d107a4c7c5a1850b22960c9c333804e865b24d4435899c864707f43bd86f3020a080410482fd01460b9c08b804d1d9d0c3617e81050402082409580a3009a04cc0fe877b0de604ac4a382e685fb0134095817f0b02013472480a303fa1e0c38c804d02fe39140e984cf124d0a6e31982010b660c8a0e1c2df1529061e0bf8ffb08a9028e051890304a2482c41e833d240e18bc1968187168600da0c3c90304a60cf4903814f05b20d9c9b0862f0a261bf444b80990192023c9269298814701340fe877b0386007c14d818703ea028c2df8e00830f070c0fe877b009a082400f8187053704ac099804d011607f43c0868f0ef61bcc3738fd90c260a6c32687330b7e27a47ce8209201215aa14dc9f9245a0dc455941878de6061a0e1c04d03fa1dec37981c3006e08240c341c383fa1dec379829b0c9a180c52281c305c50a6e0fe877b0de6184c39981a5137e3e740e1c209006d06962de8a70830f133c1ab404d809a061c1a181a50a22430a0d2c83d1d421ffc0e18cbc830f013433d87ff03fa1dec3a6818706ca46d419e92070a2e050c14d862f0cf619c42e1814303fa1e04347877b0e9a3f643ff812b0b7e43242f681a509ce4a0214dc65b0536019415eca25097628ba14dd1e509cd061e0fe877b009a1ffc3098187273e1ccc0ef89e6830f01340c381dfa12e32f4059849110590136317867b0256013414d8ee5068a0d9433885c303fa1e04347877b1fb21ffc30982fd03be04cc1e6932f1449077e15e81de85fb0af402685bf25c50af6095804d0cf60a6c77283450ffe18bc0fa83b51a32488c3b2429b857a00dc02681fd0efa1dec7ec82090ffe04ac30989e705361a1c093864b0bf20ea215ec04d006e18bc15e82d90ffe2d0c30842bd809a061e15e80370412184c37982e30716180c399404d8cf61ffc3178fd903fa1dec41e804d030e19cc28b82fd006e08243a6829b0b7a24945218a73263a29d20c3c12b0ffe3f640fe877b107a013484b803704121e0c38c8347030e072c17e829b06ea16f452942fd806e08243798f9d21ad061e65e80b5009a00dc33d87ff0c5e061c6e8827b0b764e041c082fd27860ba469a4187809a00dc10487ff0c6624ac095883d0cf618bc91381fd0ef61bcc7508fd9020a0e0400c8315061a2e8416982e3053616f4492404da12e32f4248867b1b1e19ec0959097197a1244048862f03fa1e0c38c81ef1d4202cc949839b075a0d1c338867312b202d44558187009a00646018fde875b18cc1d681cb06ea2f921d6c4911b1d0a6e309873305364e7a03cc75700f10ea652c8a970c5a27b21d0c5b7266643fc6e38674873f0cf49b2432982c2100217bc60d0f0e19ac82842759b024d020ebd35302fd05867b28d6520ea359484b81d702c2309a0ebc35b03ae16c48d286271d6e0bdc6ba41d79aca309a095c3290256425c9de412b86520cfc9a2812b006e19f4851835b0c5e075c3198f371a523cbc841838f1fde09d489985bb0ad215540a8412ba1460d6c317867d06520cfc0eb8633020a3cdc6949077016e0e3c1df92db04ea04ac6b88c2a86530e7c0eb863300a63f640fe809d21463a243bd85170ba24b6c379874d041248d48119085082e0ca45b582d305c64e7c0c08fab09ca16fc8f2439f813a075c3178037072730649158f71207d0e3616182c50a5a30fa1c5c9e71f3a4b320ebc38b0c66075c01b81f51a3a16ca0ebc7ff071608242b381d70b2a48ec6c085bd05350e2e3ff8633247641d42b58569076a08246c085bd1bb20a6a1b8d173102608242ca809a86db3dc42b5436b98f62aaa1abc81502fd0ce67ce893c859b13642668b82857b1dec0fe426d870e04ca0a4c4a503fd036616680d9171a00dc1048a8f057a233c0fe877b0de63e740f48ad881b309b45898a8f059a2d8c15e83390412084c4e880d90b62005c2de82bf1c3a1da43b986f30e323e743bf8ad9068e05221a8c2e1049a16ec665906a81b30b345b182bd06722744104826d16262a3c2de82bf18f62b641a880d90c96149c5ca40d9857a0ce41048a8f04da2c4c63d8ad9067640441a380d886a30af419c8209151e09b458982cd16c616f463d8ad90676274415f8f3d1746192480883470c5640ec16c907a867315ac1a8896f067209b45898a8f0c2e0b345b185950b62005c4e8847d057e218c5f0840517d90d461668b6316f22a3c08b856b0b62005c2de83a70c010ce62b582bd068609b45898a8f0c2e0b345b185950b6218f400b89d122320afc5ca864b10c50b365478b79059a13445cd42cd867219545bc82bd003e25bc467934306ee20441668ad886730af400f896f16f209b458989d109a22e6c2879047057e38e456c42bd94620af45188339173613445bc433993a22a3c105862b0672040400b433984da2c4c15b80630b4a0c6e11d86d90dba1b9c3b9809a857b0c6c5c6426d9eca2e3454782bd1462) (ReplayFast.packedGroup 6 0x15c30a8a80811b02ac324861702ce16fc3998769011a060458c85b1000a06144d541818b2a16fc32480570302487a0b3cb1b00ae2ea2046c5bf0c2e1ccc38880ab011a059c632408d81561a0406840598cb601941b2816300b22ea40bf89751d0e170c4eb85a5011a20f451b408d841610d444c405982c6023432d806506ca09bc02c81d303423d8c54c8f011476015c26081d08343196c032848106ca02ac8d285170a8e1d7c38c8379107a05ba02cc6f30cb601941b289291e02241c0d089190b4a016407b426f8cb6019424083650e221d643b4883d04de074c4bb89191d0e16fc15d85c30bdd09be32d8065090231942a392651475023632d806506ca02ac58d8b191d0e12042e189ab0b4a09bc3b485f1011a05ba137c0ab14b2185c3798f01140a01640bd416382c620f40b183170cb60194055826f0533136451b426f8cb6019413784d9163109be03281fd0f061c643c0868f1fb23b649978c65245248b422d84830532069c1a988dd04dd058e16c8163056334c403c4163861628dc2618a2e81573d947b182fd025607f4065877d0c920c2405581630e4e28da0b1c16301563d9417e812b019619240fe877d1fb23d8c19680370412090404e8ac1056227ea196c50f23b20cb40b1c0ab1eca0bf40fe812b019619243be8f630e4e27b2055c09d01563d9417e812b019619240fe877d1ec63fac0b1906314e9058e7b282fd01563fac01b82090256032c30d8fd902c502ae1848f6505fa07f43bd86f302fe25d404e8455263202aa184c09d06120cb67b282fd0256032c30d8fd902c6082401b830d820a4b6a184cf6524860bf2181c111022a258217ec30915320c0c57082d523460bf44bb8b8326d216f47f58b6886132ea42628b9686074be417eca3b15320bf40658065013a2b8416a93451532083c4ed806308b90bf64ed8a3b0b7e3d8c6428f4715323a6c0c842ab822e2e0a141c5bf0b7a2872138c64925f509ae37d889c84bb0e040334247809a37242e282aa841f16642d08b8c836b022c08a817e83470f9c0024171895a424208dc1b507c6118413840c187b20012051c247219a0a0a027c34d1f1d001602780a3000902fe2888308800b00143648b3681470fec94b40178c4e0d940b883030ba500160518017017e15cc002804f01be2aec0608a6f0c2e046c59785bd064631ec1608651169e082438886fb265a09aa08dc0df1576007c9b5895500ca0a2c59d4017800a1b340518573017e037c00b81a3023644aa0d1c04f097e034208dc34d097e2aca06fd0970676457406f405fa12e0cec06f40058ae6030408d836f00be0aec10786210b8a1b3416488f50346060c82e876717c63b74002865e841f046c02f82bb017e0304366859b01ee29ba0d1c59b229e0b245f5405f82360dbc05f8573142e171436688870592166c8958347069a20044fa820f13ca013c36681470f1a017c0d1925f04ba045450641a393ca185c2b38fc71f8a01240d18d57027e31a20d1c04f01824cd42da847708d6113404f8a0b23ce284a02fc04f23d60b641e285bb23c60cbc061805f0345083e027862b06da3aec1ca878d06ba4cdc1ce41818b8a49a208dc0a314a227fc05f8af70c2e23d436640bf8182028c366859b0302294405f888701ee27fa05fc0a30302294402786790c4e196c41e8aa7017e2bcc3ff932d00ca24fc3718aec817f028c0c0804f107a2a9c52888650cf2189c1078aeb24f624fc2ea80bf0c6e046a107c0a303022a9c52880c10645060602786cd041e060438882fd24f60afc4279375002d0bf60c087690e22083c02786cd057e166c05180c105921dfc7229129068e072c0f48e871002170c2f88479028e213c7d08913142621c465e4181809e1b342cd80c10de61d0c0c0912903d2279450688b1022a0e9490882e68303083c41e82fd22e2013c93d8923148220a435f81cf07063dac29f818085fb0bf43648ab285fb013c93d86f307063e7a107c04f0d9a0afc2cd80c12252083c41e82690b7a2ac417e8a610de63e7c08a8b2485fb013c06086790d9a166c15f9129041e09a42de8711057e213c7d0894b09ee2caa134d1fd1df1083e060804f03d2282c4f285bd23fa40420f4cbd3250e49f20e0c2bb260d04ee4ef91530f41028e7b2804f809e028c0fe813b0ef502be3f180af041d04ee30980c12179029610581c08147013c0518209020a0802051c04f014a028c0f486cd03fa1e0c38c87810db61dec3798fd905ce09a404e89ff110e04ec72241e9809a013a052c0a3009e425c02681fd0ef61bcc08282010b6608242b48f9d014a3cec1bb898c814b425c22f81e91319028e02789e5009a29bc082804f0c2607f43be80a3014a294419f87791dba29ac00b85c524f248640bf8e3714cd02961b7804f03fa1e0c38c91b30efe1ac2051d09701821d5c8318a60809f29b402789530d32028c57a80c1014a0d0c17e8ab90e762d449b2907485fb013c4a9915d014b028c3538a1505fa013c4a9869901462bd430b80c10ca231ec5e98ee90df62ae41a3823d014a0b8a17ec20b0d61013e027830d01462bd418b8b510d9a1dfc38886f305f90c36027832d169a1ffc186432d809e0c5c0b280a315ea185c44d80c100ae2854196832313662cb2191c61706450cb6027830d96920a2c59c404f95720c34027856f074a0eac59c430d8182)) (q (ReplayFast.packedGroup 6 0x1f204dc20b056e185c168407d80b2026c03e81fd0ef61bcc00f915d006e0824052812b14b23e7455640a580fa07f43bd86f300b2007c01b820902ce0afc052416793263e744cf40a580fa07f43c1871906e60d1c02c801f0f021a3c0528a75064216f40b340a580fa00dc10481fd0ef61bcc1718f9d0c0617fc97d8ac0813701f40fe87830e321e0436d877b0de63f64095816f013628144f689871c8a02940bb8987036e27b2052c07d03fa1e0c38c812b140a39143c086db0ef61bcc7ec81bf006d026e03e81fd0f021a3c3bd86e71fb202940be80370412026a0bec07d02fa0296095807d14b202944d5417d83fa1e04347877b0dce3f6404d817784120c3209dc24d149104ae0bb812b013a2922095c13b00fa0b5c095413b827605dc04e89fa825701647a2813b00fa001414c807d0256001406585a11a6d05de02c8f4500fa05dc922807d0256032c09d81771fb23e8c3c0868f0ef61b9c0fa8209132602bc4f6417780fa3f6402c8f4500fa04ac0658241041207d4754413b80fa016400f8037041204ac065915d1e8a04ec7d187810d1e05dc1208ac108aa1e4c9d885c5074a2b7c86584d9000905de3c0868f00b2007c065817f14ea11fc9d885bd242a0e9454b90cb248904ee02c915d00fa007c01b82090b4626e44c98305133d01f603e805922ba04ea0b1c595260104ee09d8b690b7a058a0b3ce1d00c9058e4ed8a9915c2468c7b1807d00b20d0c09d8b6906462ea428892f71fda2c6c1ff80ca80fb3d8c0b18ae102ce032c02c807d1e8a2c6c51d82bb234604ec7098b6902ee11f4002817d171a171431081c082fb163c2d6891b047a07320bbca3b00b201f47a28b1b0576059c065816315c204ec7098db105763b642f78595192e15a48c8841a80fb059c0658a3b02c6468c09d8e1316d22ea47b1915501521cd43478f25082e1d841d285690b2a01f44ed416782c6468c51d813b16d23d8c0b38b1b02ee07e45d441779476058c0b38b1b057604ec5b4865b00ca11f47b191a31c26239c65e80b502ee083c83841778c5e0bec4ac416780b23d1454c865b00ca28ec0b191a3175206144ed41639476058c09d8b690cb6019423e83d51ec6016404e8b1b073e049c5d48495041e07e42d98bf082c728ec0b18f6302762da4002847d2402276c2d2817a82c704ec0a6816321964e641dc8fc482c704ec0a6823d0196480451d8b8d0b8a3d8c0e4809d163505362dd891b0736109400882910add04ee02c801f147616fc0a688e7027645cc8c783b51026276c1048b8d091e05dc2ca82b90b8a17b43b486f303022b847ce8a98827701640a6865b11ce058c04c816715c204ec0be8685032306bc0c0c33d05b2373c197887b04a2052c064417d8322059e0b185690b2a15bc104800500b2007c51d8167068234545d48481153216fc4ed82b91f363e720b3c059003e058c2b782091476059c0a64163800a016400f8a3b029a05f457081631e8a2a64931816782ce2a620bec0590776239c1d9835d068e06040be8b8c8303060402c801f0776239c1d98a9b0c620b2a0c0c14d00b2007c51d9175170618542df8649215201c44ed417d9706185402c801f147616fc0d0814c82ef121c244416796360aec38941098c62310c4d2810903390536032814d02c70b345d4414d8196077c02c413ba1f20162055c47d0009025e324826c811b1924309877b0ef21e0c3998edd0e32177483f4059811a019404b86130c9205341818059006e082426b82e704d62d5202cc0970276053418180ab00b2025c0468005039e0ed40fe8d190ef6020c35f8176829b05f404b413b89ae2582055c0ab25e6025e046800500b2025c05587a2812f2a644bb808d00ca192404b8a3b24c616fc1c38b82812f0164046806501562c6c4bb81cf027600148c78b8d06960d1c24683b503de2a640888d2f15c20b6419d809725ca02440d889db062a3c3c9898fc704ee235a09dca99011a01940558b1b12ee04440e78d2f15c23d8c3248b69113a16f438c8fd326ce31941a38b271475023604683d509be0e5a046c08d099225aa046c14d00f2044402c867f0156135409981cf1a92391415f85a515961c4461986f316aa0b9c1e3820b144901e626a8a8080b301e402c80ab098a2c3a02cc07900b21314545405980b201e40468939027625ac0b3851c827701e426d8064811b0234065806509b204ec24084c11b3216544e681d310d60afc38a87170d1e1d6c2f8928d0a8d04ee57082ab03a6099c15f89da811b074c046813b03da2b8209dc2d5069a34bc37a82092152313c155408d83a602342de816305aa0d3409d8d2f0dea045c10493271701058e56093a9000a1334565408d8c2e19240e9804f0e661c44435899e80f301640558b1902fe25d422a8d4913ad01660b180590196192403c897712ea02347808919120e24a430b80ab128a07e44ad93a9030a00120b3c2bf120d02361a3807912ea02ac4a280590196023448c82bb06e61c3c76e866312d502363df818080f30164055816305b202340b3887900f228120d0c6210f2d059e0b18059011a059c51b88e103030b6403c416782ce185c0b18059011a032c16c82b11476074c324818106f21c4438b87330eb60a0c9d4800509023dd42a34181815605ba0b3c16300b2023416c883500f227b2046c0cb0c9202ac046817f14b2) (ReplayFast.packedGroup 6 0x1fe217805a80fb024c92340338b361d7200cc33b05b2084c12482070f860a8a00bc0d91b32005c034839907f215f200bcea10c4e006403e8e871e16366406c846300661ffc31380171802012c877828d06220b7416d82d918361b7a00bcf65006601f48d28e871d4219fc2a583e9002e19641a281e126f501f66cc85b100fa472478582ef1b320364178834700fe3d94019800508c616543ff82c901e203cc2648071278e261463e83f3256503ce164800508c63c6411c84c9278d03c63ff89631e320b1a03ed28f0cda01f42358d991e160ba41b480d905e23a84313867f07d2063c24893210cd103b630b930081b315bc03fcd990066189c8118f710ace01fc076809f1fba48342c5932880ff00cc6cc8f0b0c4e3e0c03f8efd0aa6297c7628fcd01e501fe6cc8f8300663dc481190a50ffe189c32b8d1f0a5a3c640968c011e3a337a019c07f006603648e485490cfe196413c85b880ff036403f80331e161ffc313867f08d603c409485490cda13dc32c82790b76425c9a3849127861a2c1768c00825303c433f855b1e16189c762851100fe0e04079c2f1180103c606c846b0cfe30142a780ef223a0fa40c740d981b203b633f83e9251e401206cc07f013e00cc2b38d98813f31dc206800480ff00cc9479120806700cc03f80f101da03a405a80b1015a0a7c6cc882d0b6219fc6c780d9200a16a404f40d9800a19fc6c78c771e764e3c04bc12d180101fe019829f1eca0b3a019c62700fe025c14091410066125c068c7ff0a5a0812019c097228219fc47d807f016a02c405987ff107a2fec01980b101de189c2b780190e723002019c07f016620b404b80330add025e04b865704fe1444287807f01a23a8407980d90a56472460a807c81e73a843138019012e143c2888dd101c2039608f8c0081b3032444f92ae81a3189c07285491d8a47242359376813f4b5c0028d990ffe4ebc63b40978cfe13dc03f867f1eca025c0728cbc812f45642b040339b3200cc2d88004806720f41ea807d0a5616a478580330b923a1c17791a880673d946cc846307aa1ffc3138ea100fa14ac140812901e6072c2d48c49009e192c845896300663c2474383bb068e4cdc9c283590bb64f02019cd9908c60f5403e852b0b52422c73c87ff0c4e3a8409480b31b320f54313873903e601f429585a904ae118c7b287ff0cfe0e8433684431bc60d6436980670d9600cc108407d813e4722038ca570276250c04b887500e21d5c555864d0266045c09840718276250c50185bf02de01c458880d104d901c60b7807d0b7e185c04b93a9000a31ec5558157162e19e43208627064e036402785990c9601c44d4415780fa025c9d480050c9205ca09dc07d012e4ea4002801f140604ec05f815716222d148a38a5702e706144d4413b94ae025c00f8a03027605be10589a882772aac04b801f0d3e280a04bc07d15f616f40b7876914ae025c4a1813b041205cc58880bf06d505ce57d816f0ed2295c04b8943027608240b98b1702ee192430b85bd0646424c642837f15561d447a3810b05c617fc189804f0d2204ca0bbc5bd02ed05ce0b78769012e04ec104894314ae2bec2de817302ef45741b5417380fa189c0b78769012e04ec4a1817316221ffc05f839282e72bec0b7876900fa4f1c948413b80fa2bec0b98b170ad616c42b789430266496c0bb8627265a1ffc05f922b2265025e0b7876914ae01f457d80970ad605cc2d8813b162d025e1048097162e295c03e928f027704cc03e8679027605de8b08b10812f2bec52b85bd012d05ce993856b01b216c4263800482df295c0b78b1101a2185c98d8afa82df185c39586f300fa2bec2de847f05821ccc55586490c96180c58b804f05c619e42938209239a280c2b78943074a10f203ec07d0602001203bcf9d1f3e082403b407d962a01f40268b1680fb26a452b817302de250c03e813282df05bc5018b150c36192400f92fb15f505ce9688b1482df2c5452b820b02de2bec2e082b282df463c92a80d88277013431787ff162a013c3718aab07d2005a098c07d15690346324864b162e02f63ff804e80fb21d42de85bf15f6280c3ab917115560a2c98c804f0de232347c9823d0496370c81c40799a460b92032d30f22fd0166285804f80fa3d9402c804f000a01f426a80d080b301f4730807d009e2c3c068805909722c6202cc12f00f9013e027805900f20012027c059106a01f431583d50b6204049d480bd14420194540817f14ea3e14324861503aa16f40fc891b009e04ec4f640bd8b6215a2052c5990009016603e862b014a02f40808005057a02f403e932d00b1032e1a6873a817b02f40b9808a817b2c0403e84d10261029605280bd0195059e16c809a819716fc065816702de001403e8649026204542bd416f82de16944eb84c1139905be06586490c2e1fe40b380cb0576192412b807d0c560dbc02c82c91d320d340bb833d26c60b6443d832f0ad215ac0a78253112d059e065864900fa16542d885ab000a059c1a3816f069a05de22a8185133d05be03e85ab0c56016416c878d1b3e21ea0b3c5bf05764acc7a084810b8a2e9a05ec07d014a032c324862b0c2e040400281670b2a16ac05e929b13b1059e612807c825704f444c40a5825602944eb84d1138504ae32d80650b4a02f610582bb00c60c6a052c65b017a)))) (q (q (q (ReplayFast.packedGroup 6 0x57a027c503009d0dc6282804e86df141c027436d8846013a1b5c427009d0da6214804e82ab0554027436789e6013a1a8c525009d0d3e297804e82a7054c027434b894e013a1a4c4a9009d0886286804e818714240274039818600e200cc22100310d0600b8882867302d438d4039817200e219bc61520f10cb684b8de0864f425c3ab432184da12fc10042cd859a16f400f8262863711fc13142fb898a09b2078c20b03f901e61318241038e091c17d80f10c0601e2189c4b904910c361da918f22610c2e065819c86130fd400243058a5e12aa181d09706a10c0677c824685ff1bfc3798f9d1b363fea01bc03726a50bf601b924883af00dc0eb4051806e014206dc03701b50bee01b895c85bb00dc3b1423f806e08fa10bc037042d096e01b825a85b700dc3ca42d7806e4cc2168c03726290b3601b8be6859700dc86342c7806e2eba15ec03715c90ad601b8ed0856700dc95042ad806e35fa018c03700610aae01b8fac854700dc71e429b806e4d3a087c037021d0a6601b8ca8852300dc88b428d806e3a52142c03723c10a0e01b8996850300dc8fa4279806e210213bc03716f509c601b8ada84df00dc5ce426d806e2a42135c037155d099e01b8b5a84cb00dc50f4263806e29ea124c03716c9091e01b8afe848300dc5b7423b806e243211cc03712f1084601b891c841f00dc52e4205806e2932100c037150d07f601b89dc83f300dc4f041f5806e28aa0f9c037147907be01b8a0883db00dc51f41df806e20620e8c0371645073e01b8b72839b00dc57441bf806e2e920dcc037176106de01b8b90836700dc56241af806e27f20d6c03715a106a601b885e834b00dc55241a1806e25220cec0371275064601b89a2831f00dc4be417d806e26f20bbc0371465053601b89d2829700dc4f84131806e262a082c037125d026601b89ae811b00dc4b84077806e272202fc03712cd013634387891e8e3e4c03b4047822a4242022d111009d00de02f8037009a135c544804703fa1de476e87810d1e04145428fd9148a011400f8a71034a17148b789df242a1e4c28b813308f244140bf40378132135c022805f003e00dc1048047020a3f547ec8241159e04c422a8f45137e02340994131813201340828fd923e21e0434784d7008e011402f801f006e08241208abd1c4a2b3a06ac4f70115026626b805f008a007c01b8209009a011c0828fd50b4647c43bd86f316e1023615f843280bf01349df4047809a011402381f500be0cf4288915d212e06747b89023031e052c046814d04a609447e2815d117a124c01f81e1096a233466a408da12e0ed404c819080bf18cc022915d020a167412381ac808f011419e81050c6645740d7829b0b660f142dc8395055a30c2022c045020a013402f808d006e08240238fd51766035448591f10ef61bcc7ce833904e224ca06ac04d020a2ecc022805f011a011c7ea804d006e082430990ad0eaa1dec3798f9d06720b9c324811720c62af2046d097008e0114082808d03ea204c1da82090b2a1d5c0268c8b009e03548f8877b0de63e7422a81a10372146c8b78ace81ab02340fa8045212e01341da8c8b0eae204c2ca8209008e041468c827b23e216e43bd85c30de63e7419c82e70f3a2a8c08b8936811b041431985b31faa00142d38047008a04142b58209009a3aa47f5805f26d647c43bd878309a61bcc38c81331f3a2dc40be8aa322dd011e023809d009a04147ea9007011a035452793ab14f903560468047008a0cfc02682ff1c6e05fc08290071faa192426192fb14e502360228047013a01340fe877b0e9a04149b58feb009e1a240bf8177037245bc5424047809a07f43bc8edd0ef63f64022810500be011c9b5804f19e21de476e877b0e9a06a40388a47069a0232023c0470b7a04c2023ca7914fa290c4ef8a52808b013406a8045008e3f542d1810523e21de476e87810d1e1dec3a686e704024dac104804f015e06a44f540d59faa168c08291f10f021a3c3bd86f30dce080410480af121e0b9a022c0470c3619240228fd50b4604148f887810d1e1dec3738037041206cc12080af25f603520d9cfd5008e168c0d940d5813a27da023cfd50b4604148f887810d1e1dec37986e7040208240578046808b3f542d1810523e21e04347877b0de61b9c1008209015e0114023c91f13e60b9c08b8a2c808b3f542d1810523e21dec37387810d1e080410480af0de64b442de804513ce24541738117263d011696885bd1faa168c08291f10ef61b9c3c0868f0402082405786f326d6013c0db83d5181e105c02289e31402462448840458f061c643c086db0ef61d347ea85a3020a1dfc72282bf069e011c11d80d5008a171432e9015145101163bc8edd0f021a3c3ce8ff50be214840228fda836f18cc082820120463f542d191f10ef23b7400285b305363adc6ba85b9078a3fe406184d3066e28a450089df13f106c63088d93191e0e8c19d8c8f049a377a0d7cf71129d06862678ad2833b14340a9818e80eb01d4763418f867a46ac79c418584fe0f0c142417d938e2b3c88f8b8e82ef24c45278837152505ce1a08ef282df140402741578cf643f209dc2b5069104c63098733222a48f2094c3a7000903ce3298a0f0e7503c607890ed23fd03c6132918b0d821b147a3871705ce098c1bc40d989760012049c6170f11) (ReplayFast.packedGroup 6 0x3cc1a382b50ce2170c0be80ed0b36029e9cc8ffe8147144c131801303660b6c63d409598f60b5432b8b211f6e032c12c8264809f192c3c48edd0f2217f40274081810214441108513012a090428c8248812b16f432985170c5e19cc1a38fb50a22088432580130cae02540518519163e115439d817e8147088432580130cae09b4138873b00e1025632586510df61e247c980950a322c7c0c3835703e6096477c409584da01c40bb82bb2021020628881bf0441013e02d93ad0cc900ee1c180ab0be5004e19e82d9009e0cd411e8331068e470c009803b0c2a192c0478bd30c9616fc3ba81970159013e0a180130076192c8ae80a3011e025404e8081013623e428f81a5009e074204ac09522ba02ea04ad15d013a00c40a1801300761854325808f012a083c04c85bf01ee465c2ca816a812b457484b80a7013a00c40a180130076023c04a804f0599025630a864b232e3be420b8347012a0d72053c14f0286004c01d86150c96425c04780a701020e542ca8775232e1a3c20b85b70b864cbc20b85bb047a004c325803b0c2a02740408775032e023c056c20f0daa026202ec64b0f1e1d4402e40a7804e094c2dc85bb08e21f6a04dc0a700e1023e00982d9016e03441b1915d015a099404d833d0b9614440ef836110b230448b481db03023b8c2ac808f19220cb2068c33d0662053c05b885922ba02b4132837501773dc492b40b7a2ba02b4132833d013602749a181ed03de04c47ff85c522560d1c16c8331028623b40bb40ad85b216f48ae809d03de04c415f80ad1ffe026c288833d0296185c42c849f073e07b43248013012619448088f4f0e320d1c1bc8331065e072c0a1825309da05748549300815b10b48ae8131013a07bc04d82b3029602b41cf81ec815b185c2cd883a8137457401d914303e502068ae82b280bb17ec348404f867a004c16c86150c9614d415d8bd30ea20d1c198832f028608f481884170b6e170c445403b80ee028c0db915d03ea004c01d8fff0b8a060c3b38edd225a147c13b403b80ee00ec1c1915d03ea0ae4009864b01ee080201dc03b1e8a04cc8ae81f50b7e01dc009864b212e0cf42c790cb07722a6c04d82008077080405181b70026022c28d915d03ea16fc325833d0c2e1e2476e803b082e16dc2e1866525860d1c0a19150807745740fa85bf0c2e028c009864b0ca21bec0db808b0a36016c303921b00ed004e0a980a3044200ec04080ad016e02e405d801300ba3d1429b403b867a088432c80d101b6070c062803b0c1e0d241988335004e0a948ab403b867a088406281c322ba013c1b7855106da066c0cc91c10076307401380f912f630da06dc35106d60172068c33d0442196405180db01a20dac02e84770b6d036e19e825126b20cca068c221018a0cf40e180d12382307454d8027066a01146f3888e81a31a140ec8318818b0d2c1b4836e814f036c13640a3a2ba0cf431782d90c22481c0a7815306ea3e141bd407b848e0afc0be405d82a608841b84001a5ee0cfc7f580df0002034c03d80a7214e425c77e80a300ba124a053c0df00f615ac201856e80f7034c00080df1fd60cfc97b80a700f6057c2b785b707621f6a03dc0a7067e01ec13f86831e5618bc85180d10a96031203dc33f014e01ec00082c30d06029c79580d3000215bc02e852d09de4d42062c0a7067e0b1419c82871fd64bdc6e886830f6a0bc407240a780021a0c053930d0f86470c0f282450d41029e05392f700020cfc0f281dd21ce3bec14080c2814f03142ac8001014d034e06190e6814f4bdc19f8feb02be1a0c406867720a61ed41c782f3014d03163178f2d017a0c8410483cd2146152c17382850de23d3c84b838c8003037c24580b51fd60cfc97b83cd0d063cac06282e921460544406856f0722422c1dc90290ab245041c2837d024a00046af8d5d1ab630346a28d59047e089c069802b052a046a174c52b08de3dea0a8c0c501be122c05a8150818b031405a80bb08d9037e7ff85b3014a037a0a8cfef02a246c20e2cc2b02b101760ee80b1016e4bdc19f8feb2146057c341880d0b6e0fdc3ed802302b2071402e4281a5ee0cfc7f590a302be1a0c84b90e105020b0c06481e506720bcc3da42819fd61a0c84b85b721c20b0c3ed80c9238a079419c82e90f69057e99a880c81bf3fac97b83cd0d06037c05e862f07360a0433992250cde0d7c0af83d908e2464c3ed428181be0e6c79683cd0d06152c2a4852d0a560cfc140909705850a061c7866d05010e6e31792f70701037e9708feb067e4bdc7ff83cd0d063cac2b58f3501be2034061905307364cd42da80c508ee057c08f83d99ae635ec2718d2c87371a0c79580c30ad23fac97b83cd0b6e0e6c3ed80b5023e01046be8c170b8a07e21ebc211035e36dc0bb43d58b7e07b21e6cf451eca0a6a1e5c6eb18f10e3605e833f0d06145c29584e5071a105c9c9838e879308040fa820b00ed0a066bb8d550bc635f20dfc281037214640df43c586da01648ca836f02de0084981400587ba00121e1c3e300090f061f28004877f0fb400243bd87e200121ddc3e10009018e0318004875f167c00243ad87de00121d4c4d500090e9e240800487470fac00243a187e600121cec4c900090e5e1e0800487271304002438b899a00121c1c5a500090dde270851486eb1384255415f89c2)) (q (ReplayFast.packedGroup 6 0x34404d84a500fe16cc03287f080ff165405e867b0926472c917831510923ed428b807f1d15015602a808583e603c400680d118f5015e05e867b0ad615a491a80e3006a031c29585cf1a7e157202ac00d00ae015403cc32b0131015606880570c2e00343268c7b04120b6c2b5807900a9015e006864d01a207bc132807918f608242b5859501da04c2029c67b00b61962027c62f01420972011c60307960b8a006c00d0046013c132826302fa014c3258603017a486c00982410de6071c388886b013a091a029c04f04ca014c04e8247067a05f413180d102cd014e02782630c2e09940be82db00a603440e3809d048e0c040548ee900ae0d1c7ff823d04820b6447788590abe478a027c09d00260c84027836500a60b240688617010a082c04c814d04760b5c053805723a607f411e80bd11de478c252851702862f7a053c0a1177d0216027820900a603440f781310422021432580bd215202da042c2110c2e194438c884e809f014c16480d1010a2f6c5ec80db06fe0b2c1648bdb17b2036c3ba868f032e36d4139823b0106013c053803a81b7052c6da8104810b0d941648053024e471c7ff80db029604140288bbd0109036e30b80db0262021411d40db81a2166c02781ef042202dc05e81570c96170c07640b783e60a647eb404f8b36185c04280a90c96180c05e82e3009e08e2029c2af065200c2011c00d01a206cc10281af03220ae410580231ffe166c02980a98b360ae407b40538c96180c05e82e308aa013e0c686f6804708140d7819104160ae430b85c90b72014c11e826b0356180c774400d907a06a400693bd057900360688205001a18bc01184550cf613dc06f80da804706b431782050c2e034400681b30c96194438c826b035211fc1c5804f0152036c0c882150426037c8b28e450686166c7788f7f03963ffc7718c42801b02f40689097021a06cc1028455032211fc30b800d004a008c1b4937d0b6e3ffc0ac85c30b3608243c987690de6496484f400da12e02dc2dd937d049600340e240b7821a02f422a9097023600360068349016d046e20b81b308fe064484b80d1185615bc2b583a50b2a10dc39b87710eba1e4c8a6826a821b425c1588c8f03c60b8416f8369038903462de826701a202f418980f281a30c842de810d038e046c0688080823720f4159410d85660d0c9b2809481e716f412040e5878638d206ecc3b000a30e2061c327051d02ee02c836d089502b66098d77078235aa051c3a118d9021604282c900622efc6da4079885a170c18b85b70b7219ec31781570cde0a5c6c3404f814600cc02d804f0342091c1078b1f0c2e02ec32880a900f21bec0f780ad1a2609aa05dc64d01c901e63ba80a90e6a082421c93111939013e190805b0066195c329804f018601e405d819c8187115405dd1b5240e4814317934c80f300cc02d80bb009e028c32b81d30c5e01e406181f5035e482408640c38ca60aec63280c30e2e145c8504079853211fc133811700f1030e33786730b860d1c42d404f8146016c32682d50066013a05dc05b014600cc061864d05aa013e05d9369009d030e02d909700660ddc06182e1037a323c1b48c2a8187016c15e40ad85ee037202dc0c3015a0394142805a81cb00cc317838103420a44123826b051e02842c281ee80b70c84056862f0186028c02d864b1f6a00cc32886fb01b6037406fc19d022e06b206ec1b124de06f206dcfb50c961a1c3a286510df63d5417382d3041206c42b780dd0359016e19080ad014600cc7da80c30c9618bc1c0865300b619cc1a38bd30ca646d40d7405b80660284061864b0cae145c77e805b082e16ec2db823d0b860724132821103ea0b2c65083aa815b02b419040cb850a4302056c0c30c963ed405180330cae02b40d08c7b041215ac2ca80cb04222f4c0c9927c819731ec104856b0b2a1cec1a381570b8603b411d40ad8186192c7da80a30f120a140ff40a380660acc0518321015a093404080cb018616f40e380d18516099a065c3210c9e02ec02793190de61c442de824110d605f205bc62f016d02ee11c8323038d02b61598657030a0acc056828f010102b61598215041218bc2dd84170642028c84b80330ca602b41b38369016f300c30840ad9f3a1bcc38886f11f263d3c31780ad0a2e19cc1a3831d0efe08ea056d01509d2051402f40a38b7a091a019c0330a26144404ac5bd04e902062de81b280bb0454027c08b0646099a019c5110442192c7da8789002600cc05184a3009e0744107826b163e0b5463d805d0c1208241c58621014d013e11085111f6a020404a80330026013c15e864b069a06e419181a4809f192c32887190cae013c1b981cd034a07e415b873b03d9028e7da8081002608840d68133036e0d3402740338a2208843258fb50ca21c643ba868f0ca618bc05180330266022c03b8a0f0efd00ce32985110442192c04a80ad01463ed43c48f4f0102004c80a841726fa3ffc0198b1f03fa0b1c8b2403391f2050c32587750d1e3d740e580b7032200cc13540b7a12205c408587e721bd02b6317820102fe083c14187f48147025428882210c963ed43c48f4f0102144c0519015085e209418d817e814711fc04540958a2208843258fb50ca21c643ba868f0f123e4c00985130cae194c13181b3048e090463d8209012a073c31780a30e76) (ReplayFast.packedGroup 6 0xcc0fb8191057e00ec2d6858f2732332c1ca827b021101f60198321068601e402b834d133501e602b8009011e00c4019826704c606cc132834d068601e40e5909d0e221dfc0be4079822a34ba02bc009011e0004099826b008e083a026c14316da08f40fb400980260024107807904d50026009804d0c2e00043248031057640441a68033051a06cc00483a50252064447a90cb1ffd00260008649057640441a680090c9214d43a386170002194437d8ec702160aec808834d0e3231940e586ef05c609cc1698083032a1ad40c888f51ffe216415e84fb0ab5013600982050402435438c8649000201ca018c01300620ab402b8fb5009a01f410781a502960d345e9407d80ae00041608711008e01f203fc1ef02762c841ff86e080fb013402b8031036e04cc86a81f4809b3ed402b8001009a0c8202bc013035a00c400f801304d606bc15d8205055a015c0c8918f070603da02bc615039a3ffc47a81908063004c0b2803104d6015c1a1936500260af202bc1ad1f6a196c00081af00ae0aec102842d0e662f4c3888c650012014e0d38775032e0dfc774827302320a4c067808906a61c2434d4031864200c40008c7a806300047da804d00fa014c32a82090c9a3ed40188bd3068e43f42e190a924f900c67da80010c9a1ccc38880530caa01341048081026200c43bf8383068e34840b4405380023ed432687330e220134104803326ca01fc0298ae701034e6496d4053a122042c1048c65039606640cf814316da08f402985ba80ff3ed4000804d00fb01e40f7404d8c9a0132032c36d089d015e32580bd05790156105823a80a30db42db85bb054e01642b780bb08a240dc0098bf2804f0db42dd8059076a0c7c8b9400984160642000d097000214f4028807d064e007c02b832100120af483a828509ba45cc0ff82090de201ea004d17100b20db402a85b70b7601940138349020e05540b78611001218bc6f3407d800214f404a407b9f3a037c1734057a2e200840128213049616ec1b6837518864b6a028c0010a7a16fc1598ae705fa204a000c5bf0002004c02881f31e8a0c8402785bf03de06bc1ea80570dfe1c440188fb680af16fc12d81af1ff60f5411e8c970b7e096c0f7803114c64872029c4450add014600985bd003e034407981cf01024bdc12381f7069a08f40288ffb0641014612386ff00f5000684b805100a60cfc19080570642014c02885bd04ce03cc0e380d300020a2c0d983030b5a0b4202bc3271a2a015c045405380a216fc15981f30a1e47642df81af06420acc0fa821102ee0a2c1b690d101b101462df864f00a20acc0fa8053231e036404d40538b7e01440f98fff0b7e0acc10683210596193c04d805303da18bc1c08f89014a45fc1cb85b31add014e312865b0b8a4d4420b836d234e147c3cf40518642425c02880c300fe014c03e80578472115402b828b00b101fe06185bd039e099c04081c7048e4c64379807b8e2201ec7db407da12e030c02d80530a1e01f40ce81a1021e063c16a808500fe16dc2dd85c3047a2b0c28f808c810b0824155871280ff0d348b9856f20da0bfc14387110e5901f6061909700ae073403f85bb192e105c08b8091246601f203fd09700ae045c251807f082e0244104856f074a12bc042874081230b9c37880859e9e469c138407fa12e015c2db85c300fa0e9486d856e80fb045c25184af0e821d2476e86fb05ca09c42ff920e80cb0ecc86d925680b7143c8b8836d15c616dc2dd824b00aa016c0ad834b004d016e287834902aa05bc94980910011015e8b8931905161bc41b68f930b7608f4125903902860156062836f0692009a029c0c3036e04cc02f81ad051a0b5403b82bf0efe01f438881450dfe0db46838b2080a30034317832700a202f42878fed050a043c0298057026606b403b81ff0de21c3c7ce80550efd015e05e867b0dc603641384055868e08244ac92da80a709f48b94051801a0c9c84b808b04de00dc11c805108aa128437c828b0e8e0db4257937d0b760e94125805506920d2c0e24051806e234a027c05700a6016c02880bd0cf6013c317827100ca09da02dc053017a192c33d804f001a016c1e3809a80b7015c14d8053017a013c317805b04e202f433d80658dc6023202dc1ad02663d2402f405780a6013c0068057017a19ec0068ef70c96026a02bc67b02e5014e027826f09a2014a02ac05906da15bc1e2821d08a1014e027827680a30034287867b2095013e0068c2725be12fc33d90c50396013c006850f091a19ec9c890c50b7e3fb40fa8c230619013e05e864b0cf6185c006804f212206b41e381f509ea01da027c0bd0c9619ec00683cd053604cc77b8651257207d2006c04f0a7a09d4006864d009e0c8c17d804f809e05fc068800d008e022a027c321009e0144029810f001a02f432680d1050a07fc0494051809e01449a2800080a3013c190867d212e058419f800d04de36f41ad90a3071e145c16184bf069e0354252823903ae4b22027c055009e0214006831701a202f41e68f9f0dee1bc437c81970d1e3d3c36293451ffe3d1474490a30b86145c02883d702ea08ec04682b90416166c94e91f7086209ca028c1c702920922027c17f079a3d14028804e80ab01540a5826304f205fc10782bb001a0c5c0298345197a07840598ea10592015c02d80bd0c9a))) (q (q (ReplayFast.packedGroup 6 0x1c2d780471cee391c017938d0d2a1a7408f814102ca386c7f28fe719d1011e0008055055215fc845822300a202e405980c705120bd403b8031023e04e46d08dab1baa00b412f85c5008e06044d0403f8002018402a82370462396c723863b0b5e088c175803f013d02167fe8006809301bc0038049055e01841d2800b0ace39ec84b85e50bc239f404288bd0b06104a042c03b042642bc300807680930abc11b806f0016159c73d400b800207ec7e083b1009218a41c089a50686002c45e4049800207ec02482610c562692037c0610072105201fc0c7253d00e62d88000800f000400385b10002366401f80391aed019e6cc800080b7309400040398072014201fc03f097e00c2020c9c109a2273a01fcd77007e00e602080391aa50106116823704663534609801b1a8d00fe0008007007e04bc4e7403f89a22702003c0411aee00fc6b583c31826118c003403f800e3dcc00080410b5635da008cf03016a16a2003cd67077e304c036805b1aa601046bb8d67077e304c8788067018235ac1e88d4d178e004401f8d470712001a02dc03b1ace01046bb83bf182603046b5878500223f2c392404180b601bc0208d5300763f2c2d4406f877635aa020c04100b70e8c6b340419b9a17846bc4039800200ec6bb80410c5200e402d858d0542394460983ad0b22359a02dc03b00723ebc7e5840b015900e601d8001008218a484b805505923f2c66580390e461cfc17c8994808300ec020805b1f963fda020c0e9008215a202dc325007635dc60980ad075a359c7e58ff0806300ec32d81330062022c042806f008a1ee403f895f0b7a16fc15f8957122e0c9c49a805b0a3e3d6a037c0850062022c01d800100aa201c288867f026616f42df8ef51306286493a82c90202018c0378c62810b00ec0008031011602140448055100e144433f83e90c7e155c4e385951e7d022601d800100aa201c288867f02660afc31f92b52651021601d80010062022c03b81330c2e192403f812f07064592041c04512bd01fe0228904806300ec29e80770c9200c403f4081807604cc32481d500ff2c04262807d8076000409986171382391438887330b7a4ea45a9407780ee13442628a7e80e300ec038407980f239ec11a823318aa01ee80688b880f308a41138225190e4034751407782fe013c03b83a9131d01de027807700c60afc03c83a900e501e6000803b00f2318c99682c880f30004288867f276d01de01d80010c5604cc1d4807582020002039c045124d017e315800080bb3c2c0004057911a000202ac05518de015c0a08e2a80af015c02a8c6f1dd604fc6ae405780aa31bc09c8dbe80ab01547158137027a36fc3598d5c80ab00048de803b00024a947998fe903d645ec991932b272a06ec32385af060d014e8de800080a3275425f89ca808b0114028802680470e0c2de802280a301141ce804f825e0002022c04513810136002854c808b000401d8133057e29fc022808b0cfe005c5be8649022238e427a8ac914460f1c147404580760004099886b0e221bcc02285b1160101162b5820923f500ee7b28000806f03349c6403386760cf441c403181ea04ca013c4c50ac5008e05591648027185c1d3817a801b11540bf896d27062e7a004c3090ace027a000c3210026002400680df0002008a004c09d0011000600483cd00260034000809d033a06b402783ab055a0e9401940138c2e000432682d50026194437d82e5001a00241e6803680270004006864d05aa004c25c93690119004e2628276801b002400988910019004e004802700264bdc8ae82ad0062007c02e40318012004c97b915d0579009e004801325ee4574011c00121220af2009c013004600241e68027022a06b2013d2d90656442a011c2ad1f6a000416e400997ca002419086170002009c01d802301860ab432886fb00f5008e01d802700620c840048001008a063c0f683ab070e0aec1d2864b004601440e740458076000419080310c923c7a01dc00100120c840188209007615bc1d283ab00aa085a01dc0270642002400080c3055a00ec0c7810f061500ee19086170002009c06182ad0ca21bec01881170f1e1d1c03a40278012009c01d864b017a137201dc009004e0c84006842d0cb600c430b80010ca21c6401d821105762f4c63280550c2e194437d8f9d00a500ee41e802700120034087934304720c8430b80010ca21bec018807b071608248b94027864200c40008117075647e41d28027006748441bf4027822e003432580bd06da01642288083231609bc01380d8806300cc01880c3079100ce01d80310642002402f8001006606dc324811106fd00ce30b8001107a07d4019865106fe1c64377816d06f100ce3258603017a0b8c04586f303a64aea018c0090642017c0d6864d006206dc019803b857e01da019c64d0c2e00048089203068e022c47780cb017900c6099800900be00047da835504010026018800d001200040db803303da004c0e681a5065607e2019c2a3018607340d29091021607441a18033055a01cc38c8379039601340cc40098012023c32480011f6a00ec0d781f502960b540398f5518f61c64383811900fd00ee03c8fb500ae00240478031001a000484b807d035a00ec7ff82710c921ccc3cd912d0a2e171419b804501b2332c0b1819080771924820868f0686) (ReplayFast.packedGroup 6 0x8600e853d252e075429e80138c92004a00ec00f003a2df402f8099004d0076007805b097e13445cf401b86da35d2001c087000500660228916802f49dc0304013804e134403e8a7e80230ea41ce8082801f019c01c8001252d002e15d82bf12fd0016001811f0166095c0028009001600bc15d800f00ea018c0a38c0a801f013c019400b8012001408f82bb04ae00bc0218bc31a66028427a80c28013018425f8070800b00140048359056e095c01d892d005e443c2cd800b0002010c0da80cd03aa2f52005c359125a00ec47a85e68013095c887800306b200ec059803f0176179c324808900f247540da4005802e044c030400380be00ac01c805f0036014c00180ad014e001402a800b0b520162002c0ad0031000e004800f092a01541de80050006004c97f801100de3a342a280ab13760afc02540138012003c24a8055077a000c00281a31d563a2c38685e30025003e00490f100ba4c2c010800f000a0074234805480433c8c1db401da1e2001406083bb00aa3ac47578e8b01d63e0c258849b019611948a08450801f00249858eab1d1a068c1d1805500061ca401e8d5b00ca12b481580708013015c0048055001e0c22004c05d267e1254004843f049e16da00cc0e91e0a43c405c401383463aca007c00b000a01a4051400b83460e846354009801231b41df8eaa801303041e18c6a800f009402f80090d4a484c01283cf000d00260128007007e0f3a003c037001e01ac0128021003a027c92d80130032017c601800700f2363c28793910112011c2b380bf040e02440264007803200dc007806b000e15ac9748008800f004c00c802d005e003c01b806b013e159c00580511f2a0e9c0038031022a01da016c019006e003c035809f004a008400e8c2b1806081c12180490016025c92d401980261a9401f878c802700dc007806b013e496c010807b0002017403380c50ace01b401690f90246006405e80b700261c7a016c07b018a01743178037004a008400e800f005a087c17780850126023418280c8805b00dc007806b013e496c03680670ace002c000938500da165404b802d074e0e2c0209008805b000422a8989005a1934067409780ca007c03f838b139d01b60688048806f00dc007806c80df0014713406581b20e4c045403b8c2a185c0394033875201fa009c595006601bc003809b036a0d644878013018500ce01d80c30066028410582b9074e06d46a1405987420014636404d825a0c4201bc00f0042048401b80b1012d00ee1d080dc806f009405a872501de039c070809f001e0074010925b004a017c601861106ea0164032400b809a002a00ac04512c9002e2a683c30029001e00380370189001e0058007018e439401d809e818f001c02a80b326f1026e0728c3a811f185c011406f97760f0c5f74041818e148a01dd19d079d00de003805500de021c01b856a8017001c005811f0a22026c0c5808e8017002c9e4804080531344030400b800e00a40054033807600ca00bc03b0841000600b800081a30a7c00040cf83d2000205fc0bf000103361348000819700ec9e340c7807642ba062c3e90001030e01d8900817b106400040bb8c82000205cc03b117502de000803b068102ce01d8806815b00ec7e540a9a78a0002053c03b0b8d02969d48000814300ec484409da65a000204dd329000102667bc8000812b00ec9784093a5560002048c03b2079023e8cd8000811b469400040898c7e0002043c63d000101ee33c800080f319fc000406f8c720002030c03b0265012e01d8afc809300ec16740478076079a021c03b03d500fe2d58000805f00ec164402d807626b2015c6450001006e3218000801700042d8802b005a07ec00d8c871de23dfc07f80fd00162164844402d807600040168c87189608cc631829d05923f84970932712d100b679480b3264a3ff407f80fd0f8900ae00085b1005a01e47238e5b189608b403d4029800e00e40178029005600b602a803b1f62201c4d2402b80f2391c1178e5a805300a40178039000e000401d862b1ef2018420a84131b3218fc025839921363ecc7e582c9257e194c32a8049180638bc07c80fb0622066c50d8fba80530004014802f1cc600e4751822f212e001c02a862b1ef200fc01582f1005900fe01d81eb12123882015ce631d2e0a540b28043204e33ec01f802b0d261a547be869d1bc608640438e5303e20c3a021c001008618ac8ce901d18063e6201fd02719f600ac9c6402f8052015401782f5005900be01c8061000e0154175802f00de3e9c023402f853a3ff4111400b8016432c01f840e805b04e46d94029805e00a401780070002013c7fe811f0c5600b401bc9a51f6100b601d816500aa08ac06b80890272062c7f3817922f6368467182f105da00ac01b86a306621a54726869d11820952014c22b01ae00b4014821a8113050470a408584060982024c03b121204740f581391b2d00be0038ffd0092015401782311c8e0bd409c8da0805f00042d88007005e012406b80851c8e00b49c686950d3a047c563816501f23f946d28ce9026a062470d4085800200ec1d282af00aa0214154822318ba014431582f500ee00c47bc917b0bbe04d44128dd30bb23752042c00700c201547d382eb008f15b4209402f80c200bc20a403f87a6031c111402f80020124042803f01ae)) (q (ReplayFast.packedGroup 4 0x45c78649002a00240068617003e008c5ac40038006004c94b809d00260042001c003000a004c00183a90031000e00780030016006c516400b8012003410585bf0016002437b82e30c0641ca005c0070b2a065c34780ae8007006c006800300260eba001c01700c2171432480090c2e002c001927d13f1000e00190f8802f4d7c030400b8b8a0024005801300c21924047400b80c22864105812b0205000e0018006801300340078007007200241d48a888013005c01780090016001c01f8039247e0ea403189e900e62a1428888f501522ed200bc007007248fc1d4809d00e500360038003001e01440068017007e006c030807f1306271c87c86210b8a07044ce401b800e00e41d44017800e00e400693850752260400780510c92001c2ca8017136e02ac83840138072001a006c0070072003404e8032801b001c01c9296800f017c04c8007001a04540da80810039003602d817f004e23c2003c05f000e026494b4007800e003c02f809902fe00a40068a89097e2a4a006c17f03aa004a003c05b000e01842688007001a0074324857b00c100362de804b014a3e52003c02b00b60094010800f001a006c2b4856b1aea029401a9023000e32ba006c4bf003e0c9c006402b80b60094010801d0c9215ec25f85bd16c10096010805b0115) (ReplayFast.packedGroup 1 0x98095001200340319297000e00fc2ca8003075200540008a2908ba0b5405f8ace8003001c01f8003252e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29092 : (runProg 6 (evenMask 217) (s29092,get4 s29092 0) p29092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h56 h64 h84 h90 h91 h106 h107 h114 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29092 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4208,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5237 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z6731,Z1854,Z1854⟩,⟨(R u57 Z2943 57),(R Z7359 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4451,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5374 u90 90) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2047 56),Z6866,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R Z7647 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4905 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z5607,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2342 u125 125),Z7002,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3593⟩,⟨⟨Z683,(R Z5062 u84 84),Z683,Z683⟩,⟨Z1644,(R Z5763 u106 106),Z1644,Z1644⟩,⟨Z2649,Z7176,Z2649,Z2649⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4263 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),Z5267,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),(R Z6754 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3029 57),Z7439,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,(R Z4515 u106 106),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z5402 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7721,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4939 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1472 u30 30),Z5637,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,Z7054,Z2415,Z2415⟩,Z3644⟩,⟨⟨Z705,(R Z5110 u84 84),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5809 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),Z7210,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u53 53),(R Z5328 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,Z6793,Z1954,Z1954⟩,⟨(R Z3119 u122 122),Z7490,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4586 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1201 56),Z5534,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u44 Z2247 44),Z6920,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3454,Z7777,Z3454,Z3454⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z4981 u106 106),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u126 Z1542 126),(R Z5675 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2461 44),Z7082,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3707⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z6063 u28 28),Z1773,Z1773⟩,⟨(R u62 Z2792 62),(R Z7254 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4095⟩⟩,⟨⟨⟨Z141,Z4419,Z141,Z141⟩,⟨Z1088,(R Z5352 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3233 u64 64),Z7581,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4624,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6946,Z2295,Z2295⟩,Z3521⟩,⟨⟨Z650,(R Z5013 u106 106),Z650,Z650⟩,⟨(R u91 Z1590 91),(R Z5718 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2506 u108 108),(R Z7135 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3784⟩,⟨⟨Z799,(R Z5192 u84 84),Z799,Z799⟩,⟨(R u44 Z1826 44),(R Z6495 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2885 56),Z7298,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4151 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4219 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨Z1863,Z6735,Z1863,Z1863⟩,⟨(R u57 Z2948 57),Z7383,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z269,Z4467,Z269,Z269⟩,⟨Z1129,(R (R Z5381 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2058,Z6881,Z2058,Z2058⟩,⟨Z3326,Z7668,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4914 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1389 91),(R Z5612 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2377 126),Z7016,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3606⟩,⟨⟨Z689,(R Z5066 u84 84),Z689,Z689⟩,⟨Z1652,(R Z5772 u106 106),Z1652,Z1652⟩,⟨Z2659,Z7182,Z2659,Z2659⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R Z4268 u90 90),Z35,Z35⟩,⟨Z974,(R Z5272 u106 106),Z974,Z974⟩,⟨(R u117 Z1914 117),Z6761,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3046 121),(R Z7447 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4535,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5511 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6900,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7738 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u27 27),(R Z4944 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1485,Z5655,Z1485,Z1485⟩,⟨Z2431,Z7061,Z2431,Z2431⟩,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R Z5118 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z5821,Z1734,Z1734⟩,⟨(R Z2690 u50 50),Z7227,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R Z5332 u90 90),Z1054,Z1054⟩,⟨Z1963,Z6799,Z1963,Z1963⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7499,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4594 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5542 u106 106) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6925,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3469,Z7810,Z3469,Z3469⟩⟩,⟨⟨Z626,Z4989,Z626,Z626⟩,⟨Z1555,Z5685,Z1555,Z1555⟩,⟨Z2482,Z7096,Z2482,Z2482⟩,Z3715⟩,⟨⟨(R u71 Z751 71),(R (R Z5155 u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z6209,Z1790,Z1790⟩,⟨(R u117 Z2862 117),Z7273,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4115⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4429 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1097 u30 30),(R Z5356 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),Z6838,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3254,(R Z7589 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z366 71),Z4647,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1368 91),Z5586,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2319 u46 46),Z6966,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3530⟩,⟨⟨Z654,(R Z5020 u106 106),Z654,Z654⟩,⟨(R u91 Z1597 91),Z5730,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7152,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3827⟩,⟨⟨(R Z806 u76 76),(R (R Z5198 u90 90) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,Z6525,Z1831,Z1831⟩,⟨(R u56 Z2897 56),Z7314,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4234,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u50 50),Z5250,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1868 u108 108),Z6741,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7398,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z289,(R Z4479 u107 107),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6887,Z2071,Z2071⟩,⟨Z3341,(R Z7694 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z452 12),Z4924,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1393 91),(R Z5618 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2390 126),Z7026,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨Z695,(R (R (R Z5079 u84 84) u90 90) u107 107),Z695,Z695⟩,⟨Z1658,(R Z5788 u106 106),Z1658,Z1658⟩,⟨(R Z2663 u113 113),(R Z7192 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4279 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5280 u107 107),Z982,Z982⟩,⟨Z1928,Z6779,Z1928,Z1928⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7463,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4554 u106 106) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,Z5521,Z1183,Z1183⟩,⟨(R u44 Z2194 44),(R Z6907 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3390,(R Z7746 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),(R Z4951 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1496 u125 125),(R (R Z5663 u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2448 u107 107),Z7069,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3671⟩,⟨⟨(R u7 Z722 7),(R (R Z5128 u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1741 114),Z5852,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2706 114),Z7242,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5340 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u118 118),(R Z6808 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7515,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4613 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5549 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6930,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3498⟩,⟨⟨Z632,Z4994,Z632,Z632⟩,⟨(R Z1574 u27 27),Z5707,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2490,Z7119,Z2490,Z2490⟩,Z3739⟩,⟨⟨(R u12 Z771 12),(R (R Z5160 u84 84) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1816 u107 107),Z6271,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2866 117),Z7284,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4434 u107 107),Z194,Z194⟩,⟨(R Z1101 u30 30),(R (R Z5363 u90 90) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6845 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3259 u125 125),(R Z7594 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4666,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1373 91),Z5590,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2325,Z6975,Z2325,Z2325⟩,Z3563⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5027 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7158,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3831⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨(R u44 Z1835 44),Z6683,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7333 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u27 27),(R Z5258 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,Z6749,Z1893,Z1893⟩,⟨Z3018,(R Z7413 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z293,Z4506,Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z5395 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z6891 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3357,Z7703,Z3357,Z3357⟩⟩,⟨⟨Z460,Z4929,Z460,Z460⟩,⟨Z1461,Z5625,Z1461,Z1461⟩,⟨Z2402,(R Z7043 u28 28),Z2402,Z2402⟩,Z3619⟩,⟨⟨Z701,(R (R Z5087 u84 84) u90 90),Z701,Z701⟩,⟨(R u65 Z1689 65),(R Z5795 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2672 56),Z7199,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u28 28),Z5287,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1948 u46 46),Z6786,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3104,Z7480,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z325 71),(R Z4564 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1195 56),Z5530,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u44 Z2243 44),Z6915,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3446,(R Z7752 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4971,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u126 Z1530 126),(R Z5670 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2452 u107 107),Z7076,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3689⟩,⟨⟨(R u71 Z736 71),(R Z5140 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1754 114),Z6001,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7247,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4403,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5344 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7547,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4619 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5554 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u44 Z2259 44),(R Z6936 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3509⟩,⟨⟨Z644,(R Z5003 u107 107),Z644,Z644⟩,⟨(R u91 Z1585 91),(R Z5712 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2502 u108 108),(R Z7128 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3759⟩,⟨⟨Z787,(R Z5167 u84 84),Z787,Z787⟩,⟨(R u44 Z1820 44),Z6357,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2879 56),Z7292,(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4440,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5368 u90 90),Z1107,Z1107⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,⟨(R u126 Z3291 126),Z7613,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),(R Z5598 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2332,Z6986,Z2332,Z2332⟩,Z3569⟩,⟨⟨Z679,Z5040,Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5756 u106 106) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7166,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u1 Z828 1),(R Z5225 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1847,Z6719,Z1847,Z1847⟩,⟨(R u57 Z2938 57),Z7347,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5238 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z6732,Z1856,Z1856⟩,⟨(R u57 Z2944 57),Z7364,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R Z1126 u118 118),(R (R Z5375 u90 90) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2049 56),Z6867,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3306 126),(R Z7649 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4908 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1386 91),(R (R Z5608 u106 106) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2344 u125 125),Z7003,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3594⟩,⟨⟨Z684,(R (R Z5063 u84 84) u106 106),Z684,Z684⟩,⟨Z1646,(R Z5766 u106 106),Z1646,Z1646⟩,⟨Z2656,Z7177,Z2656,Z2656⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4264 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5268 u106 106) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),Z6756,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3030 57),Z7442,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4519 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5411 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7725,Z3378,Z3378⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4940 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1475,Z5652,Z1475,Z1475⟩,⟨Z2423,Z7055,Z2423,Z2423⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R Z5113 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5810 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2684 56),(R Z7217 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4311 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1050,(R Z5329 u90 90),Z1050,Z1050⟩,⟨Z1955,Z6794,Z1955,Z1955⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7491 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4587 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5535,Z1210,Z1210⟩,⟨(R u44 Z2248 44),Z6921,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3455,Z7798,Z3455,Z3455⟩⟩,⟨⟨Z599,(R Z4982 u107 107),Z599,Z599⟩,⟨(R u126 Z1546 126),(R Z5678 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z7084,Z2463,Z2463⟩,Z3708⟩,⟨⟨(R u71 Z746 71),(R (R Z5149 u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z6127,Z1787,Z1787⟩,⟨Z2825,(R Z7255 u28 28),Z2825,Z2825⟩,Z4103⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4422,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1089,(R (R Z5353 u90 90) u106 106),Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z6834,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3234 u64 64),Z7583,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4631,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5565,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,Z6954,Z2310,Z2310⟩,Z3524⟩,⟨⟨Z651,(R Z5014 u106 106),Z651,Z651⟩,⟨(R u91 Z1591 91),(R Z5720 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2521 57),Z7145,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3800⟩,⟨⟨Z800,(R Z5195 u90 90),Z800,Z800⟩,⟨(R u44 Z1827 44),Z6505,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2888 56),Z7300,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4223,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,Z5247,Z875,Z875⟩,⟨(R Z1865 u108 108),Z6737,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2956 121),Z7385,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4474 u106 106),Z270,Z270⟩,⟨(R u7 Z1132 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,Z6884,Z2061,Z2061⟩,⟨Z3328,(R Z7689 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4916 u84 84),Z440,Z440⟩,⟨(R u91 Z1390 91),(R Z5615 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2382 126),Z7019,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3611⟩,⟨⟨Z690,(R Z5071 u84 84),Z690,Z690⟩,⟨Z1654,(R Z5773 u106 106),Z1654,Z1654⟩,⟨(R Z2660 u113 113),Z7186,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4271 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z5275 u106 106),Z976,Z976⟩,⟨Z1919,Z6762,Z1919,Z1919⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7448 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4546,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5512 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6903,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3385,(R Z7741 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z531 91),(R Z4945 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1487,Z5656,Z1487,Z1487⟩,⟨Z2435,Z7062,Z2435,Z2435⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R Z5119 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u50 50),Z5822,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2694 114),Z7233,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R Z5333 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u118 118),Z6801,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z334,(R Z4595 u107 107),Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5543 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6926,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3489,Z7824,Z3489,Z3489⟩⟩,⟨⟨Z628,Z4991,Z628,Z628⟩,⟨Z1556,Z5686,Z1556,Z1556⟩,⟨Z2484,(R Z7097 u28 28),Z2484,Z2484⟩,Z3733⟩,⟨⟨Z758,(R (R Z5156 u84 84) u106 106),Z758,Z758⟩,⟨(R Z1813 u107 107),Z6245,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2863 117),Z7275,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4119⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4430 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),(R Z5358 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6840 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3255,(R Z7590 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z367 71),Z4654,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1369 91),Z5587,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2320 u46 46),Z6969,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3531⟩,⟨⟨Z657,(R Z5021 u107 107),Z657,Z657⟩,⟨(R u91 Z1598 91),Z5731,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7153,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3828⟩,⟨⟨(R Z807 u76 76),(R (R Z5199 u90 90) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u44 Z1832 44),Z6529,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7322 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4235,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),Z5251,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1869 u108 108),Z6743,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7400,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z290,(R Z4480 u107 107),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,Z6888,Z2074,Z2074⟩,⟨Z3351,(R Z7695 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z453 12),Z4925,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1427 91),(R Z5620 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2394 126),Z7038,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3616⟩,⟨⟨Z696,(R (R Z5080 u84 84) u90 90),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5789 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u113 113),Z7193,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4283 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5283 u107 107),Z983,Z983⟩,⟨Z1931,Z6780,Z1931,Z1931⟩,⟨Z3071,Z7465,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4555 u106 106) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1189 56),(R Z5522 u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u44 Z2196 44),Z6908,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3425,(R Z7747 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4968,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R Z1497 u125 125),(R Z5664 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2449 u107 107),Z7071,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3672⟩,⟨⟨(R u7 Z723 7),(R (R Z5129 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1744 114),Z5868,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7243,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5341 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u118 118),Z6811,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3202 126),Z7517,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4614 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5550 u106 106),Z1235,Z1235⟩,⟨(R u44 Z2256 44),Z6931,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3500⟩,⟨⟨Z635,Z5000,Z635,Z635⟩,⟨(R Z1579 u27 27),(R (R Z5708 u106 106) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2495,Z7123,Z2495,Z2495⟩,Z3741⟩,⟨⟨Z774,(R (R Z5163 u84 84) u107 107),Z774,Z774⟩,⟨(R Z1817 u107 107),Z6273,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,Z7285,Z2868,Z2868⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5364 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z6849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3260 u125 125),(R Z7595 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z386,Z4667,Z386,Z386⟩,⟨(R u91 Z1374 91),Z5591,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2326,Z6976,Z2326,Z2326⟩,Z3564⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5028 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5752,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7161,Z2613,Z2613⟩,Z3832⟩,⟨⟨(R u1 Z814 1),(R Z5207 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1836 44),Z6713,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7334,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4251,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5259 u107 107),Z940,Z940⟩,⟨(R Z1894 u53 53),Z6750,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3019 57),Z7418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,Z4508,Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5396 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),Z6892,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3372,Z7707,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4930,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),Z5630,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,Z7046,Z2404,Z2404⟩,Z3620⟩,⟨⟨Z702,(R Z5102 u84 84),Z702,Z702⟩,⟨(R u65 Z1692 65),(R Z5797 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2673 56),Z7200,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4295 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u28 28),Z5290,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1949 u46 46),Z6788,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3106,Z7481,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z326 71),(R Z4571 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1197 56),Z5531,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2244 44),Z6916,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3449,(R Z7757 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z557 12),Z4977,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1535 126),(R Z5671 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2453 u107 107),Z7077,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3690⟩,⟨⟨(R u71 Z739 71),(R Z5141 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1757 114),Z6011,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7250 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4414,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5345 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z343 7),(R Z4620 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5557 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6939,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3512⟩,⟨⟨Z646,Z5004,Z646,Z646⟩,⟨(R u91 Z1586 91),(R Z5715 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2503 u108 108),(R Z7130 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3762⟩,⟨⟨Z788,(R Z5170 u84 84),Z788,Z788⟩,⟨Z1822,Z6359,Z1822,Z1822⟩,⟨(R u56 Z2881 56),Z7293,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4442,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5371 u90 90),Z1108,Z1108⟩,⟨(R u56 Z2036 56),Z6860,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),Z7625,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R Z5599 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2334,Z6987,Z2334,Z2334⟩,Z3570⟩,⟨⟨Z680,Z5049,Z680,Z680⟩,⟨Z1638,(R (R Z5759 u106 106) u107 107),Z1638,Z1638⟩,⟨Z2635,Z7170,Z2635,Z2635⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6720,Z1848,Z1848⟩,⟨(R u57 Z2939 57),Z7348,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4215 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5239,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z6733,Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z7365,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,Z4463,Z267,Z267⟩,⟨(R Z1127 u118 118),(R (R Z5377 u90 90) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,Z6875,Z2052,Z2052⟩,⟨(R Z3315 u120 120),(R Z7650 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4911 u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1387 91),(R Z5609 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2345 u125 125),Z7006,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3595⟩,⟨⟨Z686,(R (R Z5064 u84 84) u107 107),Z686,Z686⟩,⟨Z1649,(R Z5767 u106 106),Z1649,Z1649⟩,⟨Z2657,(R Z7178 u28 28),Z2657,Z2657⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z5269 u106 106),Z971,Z971⟩,⟨(R u117 Z1909 117),Z6757,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3032 57),Z7443,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4523,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1169 71),(R Z5417 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7730,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4941 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1476,(R Z5653 u106 106),Z1476,Z1476⟩,⟨Z2429,Z7056,Z2429,Z2429⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R Z5114 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5816 u107 107),Z1712,Z1712⟩,⟨(R u56 Z2685 56),Z7222,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4312 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5330 u90 90) u106 106),Z1051,Z1051⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R (R Z3121 u108 108) u122 122),Z7494,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4591 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5540,Z1222,Z1222⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6922 u28 28),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3456,Z7800,Z3456,Z3456⟩⟩,⟨⟨Z609,Z4983,Z609,Z609⟩,⟨(R Z1547 u90 90),(R Z5679 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u44 Z2472 44),(R Z7085 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3710⟩,⟨⟨(R u71 Z748 71),(R (R Z5150 u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z6145,Z1788,Z1788⟩,⟨(R u56 Z2830 56),Z7263,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4113⟩⟩,⟨⟨⟨Z164,Z4424,Z164,Z164⟩,⟨Z1092,(R (R Z5354 u90 90) u107 107),Z1092,Z1092⟩,⟨(R u71 Z2007 71),Z6836,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3235 u64 64),Z7586,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4643,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5570,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z6957,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3527⟩,⟨⟨Z652,(R Z5016 u106 106),Z652,Z652⟩,⟨(R u91 Z1592 91),(R Z5723 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2522 57),Z7146,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3823⟩,⟨⟨Z804,(R Z5196 u90 90),Z804,Z804⟩,⟨Z1828,Z6513,Z1828,Z1828⟩,⟨(R u56 Z2891 56),Z7301,(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,(R Z5248 u106 106),Z878,Z878⟩,⟨(R Z1866 u108 108),(R Z6738 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2957 121),Z7390,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R Z4477 u107 107),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z6885,Z2067,Z2067⟩,⟨Z3333,(R Z7690 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z446,(R Z4919 u84 84),Z446,Z446⟩,⟨(R u91 Z1391 91),(R Z5616 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2384 126),Z7021,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨Z692,(R (R Z5075 u84 84) u90 90),Z692,Z692⟩,⟨Z1655,(R Z5781 u106 106),Z1655,Z1655⟩,⟨(R Z2661 u113 113),Z7189,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4274 u90 90) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5276 u106 106),Z977,Z977⟩,⟨Z1924,Z6767,Z1924,Z1924⟩,⟨(R u121 Z3055 121),(R Z7451 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4547,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5513,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),Z6905,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3386,(R Z7743 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4947 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1490,Z5661,Z1490,Z1490⟩,⟨Z2437,Z7066,Z2437,Z2437⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z5120 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u50 50),Z5837,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2695 114),Z7236,(R u114 Z2695 114),(R u114 Z2695 114)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4379,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1058 117),(R Z5338 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1973 u118 118),Z6804,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7507,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4603 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R Z5544 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2253 44),Z6927,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩,⟨⟨Z629,(R Z4992 u106 106),Z629,Z629⟩,⟨Z1557,Z5691,Z1557,Z1557⟩,⟨Z2488,Z7102,Z2488,Z2488⟩,Z3735⟩,⟨⟨(R u12 Z765 12),(R (R Z5157 u84 84) u107 107),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1814,Z6247,Z1814,Z1814⟩,⟨(R u117 Z2864 117),Z7276,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4431 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1099,(R Z5361 u90 90),Z1099,Z1099⟩,⟨(R u71 Z2016 71),(R Z6841 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,(R Z7591 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),Z4655,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1370 91),(R Z5588 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2321,(R Z6972 u28 28),Z2321,Z2321⟩,Z3533⟩,⟨⟨Z663,(R Z5022 u107 107),Z663,Z663⟩,⟨Z1603,Z5733,Z1603,Z1603⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7155,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3829⟩,⟨⟨(R Z809 u76 76),(R Z5200 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u44 Z1833 44),(R Z6551 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7326,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),Z5256,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1870 u108 108),Z6745,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7406,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,Z4486,Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5390 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z6889,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z456 12),Z4926,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5623 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u106 106),Z7040,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3617⟩,⟨⟨Z699,(R (R Z5081 u84 84) u90 90),Z699,Z699⟩,⟨(R u1 Z1666 1),(R Z5791 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z7195,Z2666,Z2666⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4284 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z5284 u107 107),Z986,Z986⟩,⟨Z1937,Z6782,Z1937,Z1937⟩,⟨(R (R Z3093 u28 28) u64 64),Z7469,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4559 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1191 56),(R Z5523 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2198 44),Z6911,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z551 12),(R Z4969 u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1498 u125 125),(R Z5665 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2450 u107 107),(R Z7072 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3675⟩,⟨⟨(R u7 Z725 7),(R Z5136 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1750 114),Z5985,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2761 117),Z7245,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5342 u90 90) u106 106),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3203 126),Z7520,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4615 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5551 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6932,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3505⟩,⟨⟨Z638,Z5001,Z638,Z638⟩,⟨(R u91 Z1580 91),(R Z5709 u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2500,Z7126,Z2500,Z2500⟩,Z3756⟩,⟨⟨(R u12 Z777 12),(R (R Z5164 u84 84) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1818,Z6307,Z1818,Z1818⟩,⟨Z2869,Z7286,Z2869,Z2869⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4436 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5365 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6851,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3261 u125 125),(R Z7596 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R u91 Z1375 91),Z5596,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2328,Z6979,Z2328,Z2328⟩,Z3566⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5029,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5753 u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7164,Z2620,Z2620⟩,Z3833⟩,⟨⟨(R u1 Z817 1),Z5223,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1838 44),Z6717,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2936 57),Z7337,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4259 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),Z5260,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1900 117),Z6751,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3020 57),Z7421,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,Z4510,Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5398 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),Z6893,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4935,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1470 u30 30),Z5633,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,Z7048,Z2407,Z2407⟩,Z3633⟩,⟨⟨Z703,(R (R Z5105 u84 84) u106 106),Z703,Z703⟩,⟨(R u65 Z1694 65),(R Z5800 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z7203,Z2675,Z2675⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R Z1950 u46 46),Z6790,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3115,Z7482,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z327 71),(R Z4582 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1198 56),(R Z5532 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u44 Z2245 44),Z6918,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3451,(R Z7760 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4978,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u126 Z1536 126),(R Z5672 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z7079,Z2454,Z2454⟩,Z3691⟩,⟨⟨(R u71 Z740 71),(R Z5146 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u106 106),Z6057,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7251 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6829 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),Z4621,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5558 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6940,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3515⟩,⟨⟨Z647,Z5010,Z647,Z647⟩,⟨Z1588,(R Z5716 u106 106),Z1588,Z1588⟩,⟨Z2504,(R Z7132 u28 28),Z2504,Z2504⟩,Z3763⟩,⟨⟨Z794,(R Z5176 u84 84),Z794,Z794⟩,⟨(R u44 Z1823 44),(R Z6363 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2882 56),Z7295,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4443,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R Z5372 u90 90),Z1119,Z1119⟩,⟨(R u56 Z2042 56),Z6861,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3294 126),Z7626,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4731,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,(R Z6995 u28 28),Z2336,Z2336⟩,Z3589⟩,⟨⟨Z681,Z5056,Z681,Z681⟩,⟨Z1640,(R (R Z5760 u106 106) u107 107),Z1640,Z1640⟩,⟨Z2645,Z7172,Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z6725,Z1850,Z1850⟩,⟨(R u57 Z2940 57),(R Z7356 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4218 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),Z5240,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1860,Z6734,Z1860,Z1860⟩,⟨(R u57 Z2947 57),Z7377,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,Z4466,Z268,Z268⟩,⟨(R Z1128 u118 118),(R (R Z5380 u90 90) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2057,Z6876,Z2057,Z2057⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4913 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1388 91),(R Z5610 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2346 u125 125),Z7007,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3596⟩,⟨⟨Z687,(R Z5065 u84 84),Z687,Z687⟩,⟨Z1650,(R Z5769 u106 106),Z1650,Z1650⟩,⟨Z2658,Z7179,Z2658,Z2658⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4267 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5270 u106 106),Z973,Z973⟩,⟨(R u117 Z1911 117),Z6759,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3045 121),(R Z7446 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4527,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5509,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7735 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4942 u90 90) u106 106),Z493,Z493⟩,⟨Z1478,(R Z5654 u107 107),Z1478,Z1478⟩,⟨Z2430,(R Z7058 u28 28),Z2430,Z2430⟩,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R Z5117 u84 84) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5818,Z1723,Z1723⟩,⟨Z2686,Z7224,Z2686,Z2686⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4371,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),(R (R Z5331 u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z6796 u28 28),Z1961,Z1961⟩,⟨(R (R Z3123 u108 108) u122 122),Z7496,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4592 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5541,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2250 44),Z6923,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3458,Z7809,Z3458,Z3458⟩⟩,⟨⟨Z621,Z4984,Z621,Z621⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z7090,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u71 Z749 71),(R (R Z5152 u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z6151,Z1789,Z1789⟩,⟨(R u56 Z2832 56),Z7265,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4427,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1095,(R Z5355 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2010 71),Z6837,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3245,(R Z7588 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5571,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R Z6961 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3528⟩,⟨⟨Z653,(R Z5019 u106 106),Z653,Z653⟩,⟨Z1595,(R Z5724 u107 107),Z1595,Z1595⟩,⟨(R u114 Z2602 114),Z7147,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3826⟩,⟨⟨(R Z805 u76 76),(R Z5197 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u44 Z1829 44),Z6515,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2894 56),Z7305,(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,(R Z5249 u107 107),Z885,Z885⟩,⟨Z1867,Z6740,Z1867,Z1867⟩,⟨(R u121 Z2963 121),Z7391,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4478 u107 107),Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,Z6886,Z2069,Z2069⟩,⟨Z3335,(R Z7691 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z450,(R Z4921 u90 90),Z450,Z450⟩,⟨(R u91 Z1392 91),(R Z5617 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2388 126),Z7024,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3614⟩,⟨⟨Z693,(R (R (R Z5078 u84 84) u90 90) u106 106),Z693,Z693⟩,⟨Z1656,(R Z5782 u106 106),Z1656,Z1656⟩,⟨(R Z2662 u113 113),Z7191,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4275 u90 90) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z5277 u107 107),Z980,Z980⟩,⟨Z1925,Z6773,Z1925,Z1925⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7461,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4551,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z6906,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3388,(R Z7745 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z547 12),(R Z4950 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1495 u125 125),Z5662,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2443,Z7068,Z2443,Z2443⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5125 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u50 50),Z5845,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2700,Z7241,Z2700,Z2700⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4382 u106 106),Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5339 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u118 118),Z6807,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 Z3181 62),(R Z7512 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4604 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5546 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2254 44),Z6929,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3495,Z7832,Z3495,Z3495⟩⟩,⟨⟨Z631,(R Z4993 u107 107),Z631,Z631⟩,⟨Z1562,Z5692,Z1562,Z1562⟩,⟨Z2489,Z7105,Z2489,Z2489⟩,Z3738⟩,⟨⟨(R u12 Z770 12),(R (R Z5158 u84 84) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1815 u107 107),Z6269,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2865 117),Z7281,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4432 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1100 u30 30),(R Z5362 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6843 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3258 u125 125),(R Z7592 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4665,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1372 91),(R Z5589 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2323,Z6973,Z2323,Z2323⟩,Z3534⟩,⟨⟨(R Z673 u30 30),(R Z5024 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7156,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3830⟩,⟨⟨(R Z810 u76 76),(R Z5201 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1834,Z6635,Z1834,Z1834⟩,⟨(R (R u56 Z2902 56) u64 64),Z7332,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5257,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z6746,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7412,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,Z4495,Z292,Z292⟩,⟨(R u7 Z1148 7),(R Z5392 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z6890,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3353,Z7700,Z3353,Z3353⟩⟩,⟨⟨Z459,(R Z4927 u106 106),Z459,Z459⟩,⟨Z1447,(R Z5624 u107 107),Z1447,Z1447⟩,⟨Z2401,Z7042,Z2401,Z2401⟩,Z3618⟩,⟨⟨Z700,(R (R Z5086 u84 84) u90 90),Z700,Z700⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2671 56),Z7197,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5285,Z989,Z989⟩,⟨(R Z1945 u46 46),(R Z6783 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3102,Z7472,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z324 71),(R Z4562 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,Z5524,Z1193,Z1193⟩,⟨Z2207,Z6914,Z2207,Z2207⟩,⟨Z3441,(R Z7751 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z4970 u107 107),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R Z1499 u125 125),(R Z5667 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2451,Z7075,Z2451,Z2451⟩,Z3677⟩,⟨⟨(R u71 Z733 71),(R (R Z5138 u84 84) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R Z5991 u28 28),Z1751,Z1751⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7246,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4394,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5343 u90 90) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6816,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),(R Z7529 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4618 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5552 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6934,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3506⟩,⟨⟨Z641,(R Z5002 u106 106),Z641,Z641⟩,⟨Z1583,(R Z5710 u106 106),Z1583,Z1583⟩,⟨(R Z2501 u108 108),Z7127,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3757⟩,⟨⟨Z782,(R Z5165 u84 84),Z782,Z782⟩,⟨Z1819,Z6325,Z1819,Z1819⟩,⟨(R Z2876 u120 120),Z7290,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4439,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5366 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3263 u125 125),Z7607,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4671,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),Z5597,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2330,Z6981,Z2330,Z2330⟩,Z3568⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5034,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5754 u106 106) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2623,Z7165,Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z6718,Z1845,Z1845⟩,⟨(R u57 Z2937 57),Z7338,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4260 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z954 91),Z5266,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1902,Z6753,Z1902,Z1902⟩,⟨(R u57 Z3021 57),(R Z7424 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R Z4514 u106 106),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5401 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,⟨Z3375,Z7717,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4936,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),Z5636,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,Z7051,Z2413,Z2413⟩,Z3635⟩,⟨⟨Z704,(R Z5107 u84 84),Z704,Z704⟩,⟨(R u65 Z1698 65),(R Z5801 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z7204,Z2676,Z2676⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4307 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u53 53),Z5312,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1951,Z6791,Z1951,Z1951⟩,⟨(R (R Z3118 u108 108) u122 122),Z7488,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4583 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),(R Z5533 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6919,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3452,(R Z7761 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4979,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u126 Z1541 126),(R Z5673 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2459 44),Z7080,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3696⟩,⟨⟨(R u71 Z742 71),(R Z5147 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6059,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7252 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4416,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R Z5351 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z6831,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3232 u64 64),(R Z7578 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4623,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5561,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6944,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3519⟩,⟨⟨Z649,(R (R Z5012 u106 106) u107 107),Z649,Z649⟩,⟨Z1589,(R Z5717 u107 107),Z1589,Z1589⟩,⟨(R Z2505 u108 108),(R Z7134 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3764⟩,⟨⟨Z798,(R Z5177 u84 84),Z798,Z798⟩,⟨Z1825,(R Z6411 u28 28),Z1825,Z1825⟩,⟨(R u56 Z2884 56),(R Z7297 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u56 Z2044 56),Z6864,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),(R Z7646 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4904 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),Z5606,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,(R Z6999 u28 28),Z2339,Z2339⟩,Z3591⟩,⟨⟨Z682,(R (R Z5057 u84 84) u90 90),Z682,Z682⟩,⟨Z1643,(R Z5761 u106 106),Z1643,Z1643⟩,⟨Z2646,Z7173,Z2646,Z2646⟩,Z3861⟩,⟨⟨(R u65 Z845 65),Z5235,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z6729,Z1851,Z1851⟩,⟨(R u57 Z2941 57),(R Z7357 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29092 ok29092)
