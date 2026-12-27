import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1035951066443415563) (lf 12013854883) (lf 12013854883)) (node (lf 15637995657) (lf 8412724221582542372950) (lf 15637995657) (lf 15637995657)) (node (lf 13208400242012121219110) (lf 127555698114586) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1008923970718318632) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 6493974564656153624584) (lf 15101206735) (lf 15101206735)) (node (lf 7449927759) (lf 127555698196516) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1008900883591462956) (lf 10403094675) (lf 10403094675)) (node (lf 12416491669) (lf 8412724198492798189612) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 855771899526119436) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 909834889216999492) (lf 974903) (lf 974903))) (node (node (lf 50031738740763) (lf 963875879145439243) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 1026938369496236090) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 855775198732140566) (lf 123710025195727) (lf 123710025195727)) (lf 3162391))) (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1080990361923141643) (lf 1368103) (lf 1368103)) (node (lf 1044953874766004360) (lf 8855473103149164445786) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 131407143297191) (lf 855775199403229216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 1044931879700398088) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 999900283486847014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220741) (lf 954863185621057590) (lf 1220741) (lf 1220741)) (node (lf 105015642841255) (lf 1080963973643714614) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 855780695619272716) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 127557845844056) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4093812749) (lf 963886877550231636) (lf 4093812749) (lf 4093812749)) (node (lf 5033746499) (lf 1117019159478976570) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 936853186164686870) (lf 53332287299617) (lf 53332287299617)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1035922479140667432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315431437) (lf 792710508083281932) (lf 7315431437) (lf 7315431437)) (node (lf 16712016101) (lf 936849888300892192) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695879) (lf 117656804573224) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 981879282807029804) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217428) (lf 6051198665889813790732) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818464107210014896) (lf 1044943976610185258) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282224791) (lf 1080963975187660854) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 8412679167994082541622) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 8781541968785162420236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17249018097) (lf 7969903274725300846660) (lf 17249018097) (lf 17249018097))) (node (node (lf 14966595743) (lf 1117009263874179083) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 8486484164185122619456) (lf 14295802051) (lf 14295802051)) (node (lf 9445746396616225063072) (lf 1044946174291296278) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3506477))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 136347495383080) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 999907976779907142) (lf 14027448523) (lf 14027448523)) (node (lf 925805) (lf 8191291205416773091360) (lf 925805) (lf 925805))) (node (node (lf 9731940489) (lf 136348502523944) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8265096202707324796972) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 6493929530858903093260) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 7674737344151785357360) (lf 2023635) (lf 2023635))) (node (node (lf 14563942549) (lf 123154362794042) (lf 14563942549) (lf 14563942549)) (node (lf 532541) (lf 963875879145439290) (lf 532541) (lf 532541)) (node (lf 14832853205) (lf 7674755343157132083220) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 1044949476315889738) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454623) (lf 1117010363385823243) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 8486484175180238897236) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382426148) (lf 7305676349792728727578) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143173) (lf 8486529212276024311894) (lf 15638143173) (lf 15638143173)) (node (lf 128108608643271) (lf 8191246166121964421146) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1117010363385823272) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 828752500516749320) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 7305703377987562766374) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 1026915282369413164) (lf 12013723795) (lf 12013723795)) (node (lf 11946721428) (lf 8486529189186280128556) (lf 11946721428) (lf 11946721428)) (node (lf 66526963769429) (lf 7674566187574735667212) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 972886383511928902) (lf 16712130775) (lf 16712130775))) (node (node (lf 119857371897994) (lf 981890281211904064) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115288670369) (lf 1008926169741606970) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099727) (lf 1044931880639922198) (lf 122610245099727) (lf 122610245099727)) (lf 3293463))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 1117019160754192486) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198019) (lf 8855464099248444571744) (lf 13893198019) (lf 13893198019)) (node (lf 8781695141208057757862) (lf 7969741125347505913888) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 9060024331) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 819749694074175532) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 936849886690279432) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 999903582021730342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8043645207327418089526) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 882806691430170636) (lf 16711885013) (lf 16711885013)) (node (lf 1121531562716496056) (lf 130857454469230) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279055281267048460) (lf 1008922873824018516) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14161584323) (lf 8265096213702441074752) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 1071961174986047510) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1008906378532012072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284170764) (lf 999887086058979360) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16040960203) (lf 1071957877122252832) (lf 16040960203) (lf 16040960203))) (node (node (lf 7600842271574581133446) (lf 123151745089547) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 1080958476085575724) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 828743704692031500) (lf 1761367) (lf 1761367)) (node (lf 9445818463007429755056) (lf 882806693846089776) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7896026205551422750854) (lf 1116992772475125814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 8412697182392592056374) (lf 2039993) (lf 2039993)) (node (lf 121510733439179) (lf 8781623033578455236620) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952513) (lf 7674755370644922777670) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095703) (lf 1008923973335646294) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 9150593972437638709312) (lf 14295801989) (lf 14295801989)) (node (lf 6778806307) (lf 1044953870872805398) (lf 6778806307) (lf 6778806307)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 999913474338046032) (lf 13893198023) (lf 13893198023)) (node (lf 892973) (lf 828753601907441700) (lf 892973) (lf 892973))) (node (node (lf 10805715081) (lf 819749699509993516) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880016) (lf 9150539918246993887276) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631447) (lf 7674521151578461880332) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1044949474571059248) (lf 1728691) (lf 1728691))) (node (node (lf 12416458889) (lf 126450682773515) (lf 12416458889) (lf 12416458889)) (node (lf 864796144030826654) (lf 1035933474257109050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 8781343815899115896854) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 1044953874765119568) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454609) (lf 1026940568519524363) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 8486511196778003169364) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909316706469) (lf 1044928582373425178) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 1035953267949748324) (lf 11611185315) (lf 11611185315)) (node (lf 14564335753) (lf 9150621006130030886998) (lf 14564335753) (lf 14564335753)) (node (lf 131407277777063) (lf 8781587012478017601562) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 1062946280693907596) (lf 1080983764853276712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 6494001586253917896712) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 1044931881713664038) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7748434236364146507923) (lf 1116987274648551468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362289702) (lf 9150620983040286703660) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709622509781) (lf 6494001588452941152268) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 972888582535184458) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214813709) (lf 1026926274868150283) (lf 2214813709) (lf 2214813709)) (node (lf 869299194036617376) (lf 1026943867054456890) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708973726) (lf 891813891356016662) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 819749693805658152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432453) (lf 9150666047623862812768) (lf 5436432453) (lf 5436432453)) (node (lf 132506789404901) (lf 828759099197227040) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302673) (lf 100064886702120) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 936853185225162760) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 855780697632538666) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256632915856606773254) (lf 1008906381418037302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843417) (lf 127555697999884) (lf 1843417) (lf 1843417)) (node (lf 208914994790460) (lf 127556637933638) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 2214846487) (lf 1026937269984591883) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 1044942875756363798) (lf 123710025179297) (lf 123710025179297)) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 1333088032240467976) (lf 1116992771199516712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6376005711) (lf 104465416757296) (lf 6376005711) (lf 6376005711)) (node (lf 15235375275) (lf 127556100816928) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473613) (lf 125353654517800) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8043645201829859950636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 7453151215494289850380) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 999900284157935664) (lf 974947) (lf 974947))) (node (node (lf 14563860629) (lf 116557292929082) (lf 14563860629) (lf 14563860629)) (node (lf 1414163272303001626) (lf 8855446061760190873654) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610245001371) (lf 855768601528057876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 8191291226307494019142) (lf 3195139) (lf 3195139))) (node (node (lf 4362346527) (lf 1026938369496236043) (lf 4362346527) (lf 4362346527)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 6125039693076896153626) (lf 15369789603) (lf 15369789603)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3539313) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1116998268757737512) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1044912088490803208) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 828759099465662500) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 864785690750451723) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 8486466138791496826924) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068439) (lf 828747003226963980) (lf 135804653068439) (lf 135804653068439)) (node (lf 958549) (lf 107764891713604) (lf 958549) (lf 958549))) (node (node (lf 828750302433935496) (lf 136348502523962) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864796144030826654) (lf 981901273039798330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338127) (lf 855771900197208086) (lf 6510338127) (lf 6510338127)) (node (lf 3326217) (lf 1071984269159415896) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 1117012563415990362) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 8855464092651374805076) (lf 14564253893) (lf 14564253893)) (node (lf 1062977070778040516) (lf 7969786158045244817434) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1117018060974129252) (lf 15369347237) (lf 15369347237)) (node (lf 972891882010476680) (lf 9150593986731289870426) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526599) (lf 6493992592248802672672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 94567664820362) (lf 3539325) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288719403) (lf 1080987063388209192) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 855777396815904776) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 891813892429758502) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1243039678052057092) (lf 100059450884107) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091751) (lf 981884780365168694) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 828755799320117260) (lf 136904298930391) (lf 136904298930391)) (node (lf 206716307161204) (lf 999913478834339920) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4093861901) (lf 1080969471201902603) (lf 4093861901) (lf 4093861901)) (node (lf 1153027619828400288) (lf 1035953265466703930) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 999900282413105174) (lf 1843297) (lf 1843297)) (lf 3178785))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 963864884028997672) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315480589) (lf 9150666050922397696102) (lf 7315480589) (lf 7315480589)) (node (lf 16175145191) (lf 1044931881311010848) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433739) (lf 105557411561483) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1044953869933281288) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303419314353) (lf 999903582290165802) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546408279781031942) (lf 1026920779927552054) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8486457137089800208438) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 972881982512627724) (lf 52232909840411) (lf 52232909840411)) (node (lf 17181802716) (lf 999917877283504216) (lf 17181802716) (lf 17181802716))) (node (node (lf 6375596055) (lf 1080980467862077524) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8855401031261475225664) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 8781541974282720559126) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 123151745237032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 15570763893) (lf 7449731147) (lf 7449731147)) (node (lf 129757540335786) (lf 8781532972581023940640) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 131950455947304) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 8855301941074556616748) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110882003) (lf 1044916486805815308) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 972881984928546864) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 117653516009483) (lf 12416376969) (lf 12416376969)) (node (lf 4362575931) (lf 9150611981338590085174) (lf 4362575931) (lf 4362575931)) (node (lf 999920078253801626) (lf 1044926382947483668) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 8781623065464292442182) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 1035945571368353878) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511622) (lf 8486466160781729382484) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859779) (lf 8191075029336124031002) (lf 1859779) (lf 1859779)) (lf 3506491))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 90673421184014633310388236) (lf 1026937269984591912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7584096337) (lf 855766401699463176) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 104465954013220) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 7674539165976971395084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 118760007991384) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429704) (lf 954868683179196480) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223011872) (lf 1080980466318344250) (lf 175926223011872) (lf 175926223011872)) (node (lf 6376054863) (lf 8781370837496880168982) (lf 6376054863) (lf 6376054863)) (lf 3260687)) (node (node (lf 11476967587) (lf 1026943869403299936) (lf 11476967587) (lf 11476967587)) (node (lf 15638077639) (lf 9150666041026793046100) (lf 15638077639) (lf 15638077639)) (node (lf 1062977070777794724) (lf 909828290133966874) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1035951068926492768) (lf 15235080355) (lf 15235080355)) (node (lf 14564335813) (lf 8486511197877514797142) (lf 14564335813) (lf 14564335813)) (node (lf 13208400238163494748198) (lf 7674728324857902694426) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1026938369496236072) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 828750301493461000) (lf 16174948559) (lf 16174948559)) (node (lf 13503521126143398363182) (lf 828755801064947750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 1008900880973791243) (lf 12013707411) (lf 12013707411)) (node (lf 12349489316) (lf 8486511174787770613804) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348821) (lf 7231844329804901122060) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 972885284000301124) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194820755) (lf 963875882702389312) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691323553) (lf 1035945568885194810) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 855780696290361366) (lf 123710025195679) (lf 123710025195679)) (lf 3211543))) (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 1080990363735162982) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7305658338692754096160) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1080990361923141672) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 104465953783816) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107185) (lf 127555698212902) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 954863185889493046) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 1116992771199549494) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 7305703363693911605260) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315186392) (lf 1071975470918910040) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1279039888104259596) (lf 963886877818667092) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 6644359235) (lf 1117024657037197370) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457315920) (lf 972881983183716374) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1080958476085461032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284219972) (lf 101164465954828) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16712081641) (lf 972878685319921696) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433759) (lf 117657073008680) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 1008900880973905964) (lf 35737416605737) (lf 35737416605737)) (node (lf 972894631594852500) (lf 6124985642184786214924) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8892402629997261095088) (lf 7969930282029413957674) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429708439) (lf 1080963975456096310) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 7969930265536739541004) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 7969930296323065118788) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 1117009265149542484) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8855419045659984740416) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 7969930271034297679894) (lf 1859683) (lf 1859683)) (lf 3522861))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 954868679756480552) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 127556637335622) (lf 14027448519) (lf 14027448519)) (node (lf 7584194605) (lf 8781587015776552484896) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 136347495235595) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804250415303) (lf 855766401967898636) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1044943977012838448) (lf 2023603) (lf 2023603))) (node (node (lf 12416360585) (lf 123154631229498) (lf 12416360585) (lf 12416360585)) (node (lf 499757) (lf 981890277923356730) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 1044949472692011028) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 8781587038866296668234) (lf 3547567) (lf 3547567))) (node (node (lf 12953329809) (lf 1117010364661170262) (lf 12953329809) (lf 12953329809)) (node (lf 14430101703) (lf 8855419056655101018196) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076771388835266596) (lf 7674611231267590848538) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 8855464093750886432854) (lf 14564237449) (lf 14564237449)) (node (lf 128108608643239) (lf 1044943975536443418) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1008926169741606952) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 855774098280972296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058063) (lf 7674638259462424887334) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 14161207443) (lf 14161207443)) (node (lf 12349374612) (lf 8855464070661142249516) (lf 12349374612) (lf 12349374612)) (node (lf 1549291054346977364) (lf 7969714092754625363980) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130743) (lf 999907981276201030) (lf 16712130743) (lf 16712130743))) (node (node (lf 119857170497674) (lf 1008911878707740736) (lf 119857170497674) (lf 119857170497674)) (node (lf 141300197695665) (lf 1026940568519524410) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245099679) (lf 8781442895090918227990) (lf 122610245099679) (lf 122610245099679)) (lf 3326231))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 1117024658043895920) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 9150612004428334268512) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 8191102054232423186464) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 100064886702087) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 972878683709308936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363537) (lf 127556100866086) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650327059) (lf 981884783653765174) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777877) (lf 891813890684928012) (lf 1777877) (lf 1777877)) (node (lf 1153058409375531192) (lf 972885284402954308) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1279055281669701644) (lf 1008922871206674443) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 7453367393773962166294) (lf 123710025212113) (lf 123710025212113)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1026920777309929512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 101166210785318) (lf 1695823) (lf 1695823)) (node (lf 16040878283) (lf 891817190561988640) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187857) (lf 123154631229480) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 1116987273641410604) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 855765302456254476) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 891813893100847152) (lf 974965) (lf 974965))) (node (node (lf 10805764245) (lf 105562176487482) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 8855419040162426601526) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 6493929535256949604372) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 8191264204709729747014) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 1008923970718318603) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 8855464081656258527296) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 8781623039076013375510) (lf 15504023779) (lf 15504023779)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (node (lf 1974509) (lf 7969741127546529169444) (lf 1974509) (lf 1974509))) (node (node (lf 11879456905) (lf 94561892663307) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 8043744281021662281772) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 118211661586583) (lf 8191029985643268849676) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 1044953872617635888) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14563942537) (lf 126453166161978) (lf 14563942537) (lf 14563942537)) (node (lf 105565935550638) (lf 1080969471201902650) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338139) (lf 6125039690877872898070) (lf 6510338139) (lf 6510338139)) (node (lf 3227913) (lf 8781623070961850581072) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079184) (lf 1026940571136852058) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023109831) (lf 8855446078252865290324) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 8781415875692177211418) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1080989263955099748) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077577) (lf 9150666042126304673878) (lf 15638077577) (lf 15638077577)) (node (lf 135805324288199) (lf 8191327230915257237530) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 368653) (lf 3441021) (lf 368653) (lf 368653)) (node (lf 1062944631225090188) (lf 1117012562409111592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 828753600028393480) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 8781442903887011250214) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1116987273641295883) (lf 1220629) (lf 1220629)) (node (lf 1396180759362289686) (lf 9150666019036560490540) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14564384981) (lf 828753600296828940) (lf 14564384981) (lf 14564384981)) (node (lf 1117028512710705334) (lf 999910180299456586) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4093911067) (lf 1035933476472012864) (lf 4093911067) (lf 4093911067)) (node (lf 1153027620231119024) (lf 1035951066443415610) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 909828289865531414) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 94561892663336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7315529803) (lf 8855473108646722584676) (lf 7315529803) (lf 7315529803)) (node (lf 136904835916005) (lf 7231916398394055458848) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 9060171816) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 8412535047308448284716) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623812) (lf 999903580008464392) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057856689) (lf 104465954062378) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777031044682629126) (lf 1026920777309929479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 8043735279319965663286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 882809989965053964) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 936859785918808138) (lf 2105581) (lf 2105581))) (node (node (lf 6375612447) (lf 1026937272601968724) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8265105220901695832128) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7453376400973216923670) (lf 123710025113761) (lf 123710025113761)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732491784) (lf 105557411708968) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 999895882152001584) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248842) (lf 1071961175657136160) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5435957261) (lf 126452897726504) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 8265006130714777223212) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 7674512144379207122956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 127555698294832) (lf 974931) (lf 974931))) (node (node (lf 10805764233) (lf 116553870163979) (lf 10805764233) (lf 10805764233)) (node (lf 1414163272302936090) (lf 9150593966940080570422) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 120410684874907) (lf 6125039689778361270292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 1044949476047454278) (lf 3227907) (lf 3227907))) (node (node (lf 6509830175) (lf 1026938372113596502) (lf 6509830175) (lf 6509830175)) (node (lf 12027664488512300269574) (lf 9150666030031676768320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892579) (lf 6493974574551758274586) (lf 1892579) (lf 1892579)) (lf 3359035))) (node (node (node (lf 1188959098322862084) (lf 3359091) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926672416781) (lf 963886874261880872) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 6493920521460625080328) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 855780697229885476) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 954857688062918700) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 8855401020266358947884) (lf 1499315) (lf 1499315)) (node (lf 135804116066455) (lf 855768600991186956) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 108864403341382) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 136347495383051) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338079) (lf 7674566193072293806102) (lf 6510338079) (lf 6510338079)) (lf 3162383)) (node (node (lf 2886000675) (lf 1117012562409111563) (lf 2886000675) (lf 2886000675)) (node (lf 15637995717) (lf 9150611997831264501844) (lf 15637995717) (lf 15637995717)) (node (lf 1062977070778040484) (lf 104465953931290) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476048404616) (lf 8486529214475047567450) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 127008828350631) (lf 828752502127362080) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 94567463469188) (lf 3359103) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662171696) (lf 909828290939273254) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220755) (lf 100064886734902) (lf 1220755) (lf 1220755)) (node (lf 105015777091735) (lf 1008906378532044854) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 855777397084340236) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583256) (lf 127557308973136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214764557) (lf 1116998269764829248) (lf 2214764557) (lf 2214764557)) (node (lf 1597507) (lf 1080989262411497530) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 127555698081814) (lf 53332690018385) (lf 53332690018385)) (lf 3244321))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 981879282806915112) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529797) (lf 999873891919446024) (lf 7315529797) (lf 7315529797)) (node (lf 16712016103) (lf 8781442900588476366880) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 116557292929064) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 864785690750566444) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 7305793452179133595690) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546515) (lf 1035927978913873974) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 8855392018564662329398) (lf 1515703) (lf 1515703)) (node (lf 1558297154224275530) (lf 999903580276899852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640652382) (lf 127557845893208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10805829787) (lf 1080980466318344203) (lf 10805829787) (lf 10805829787)) (node (lf 6778691653) (lf 9150548936441364922432) (lf 6778691653) (lf 6778691653)) (node (lf 8302034753247350751392) (lf 7674755344256643710998) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702001000833034) (lf 125351036928040) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989319) (lf 130854232694894) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 7674755349754201849888) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 131948911853579) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 8781316788803793485836) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 999903582692818992) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 117657073008698) (lf 14564139159) (lf 14564139159)) (node (lf 4094124077) (lf 9150620988537844842550) (lf 4094124077) (lf 4094124077)) (node (lf 990912328639266970) (lf 7305703368091958116372) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 1080981567373705302) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859747) (lf 8781370839695903424538) (lf 1859747) (lf 1859747)) (lf 3522875))) (node (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651596) (lf 1035944469373550632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223377) (lf 828747002958528520) (lf 6510223377) (lf 6510223377)) (node (lf 62129856897071) (lf 882806693040783396) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 963864887586111532) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 7969687071156861091852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 122058542874718) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320413320) (lf 954868679756480523) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441187618913386528) (lf 1117009263874179130) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376054815) (lf 6493992586751244533782) (lf 6376054815) (lf 6376054815)) (lf 3293455)) (node (node (lf 12013838499) (lf 1026943867054456843) (lf 12013838499) (lf 12013838499)) (node (lf 14027382921) (lf 8412697199984778100822) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 936849887898239002) (lf 1892455) (lf 1892455)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1080987064931844192) (lf 12013887651) (lf 12013887651)) (node (lf 15638077637) (lf 8855446079352376918102) (lf 15638077637) (lf 15638077637)) (node (lf 13208400242012120989734) (lf 8781532969282489057306) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1035945568885194792) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 855771899257683976) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 828759099599880230) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1008900883859898412) (lf 14161191059) (lf 14161191059)) (node (lf 12349489300) (lf 8855446056262632734764) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882133) (lf 7305631306099873546252) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 999906881764573252) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871821664394) (lf 981890280943468608) (lf 86871821664394) (lf 86871821664394)) (node (lf 141300197744817) (lf 1080981565829988410) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162959) (lf 7231916392896497319958) (lf 123710025162959) (lf 123710025162959)) (lf 3227927))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 1117019160485757030) (lf 56627600613411) (lf 56627600613411)) (node (lf 6107521091) (lf 9150666044325327929434) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 7453232291282698944544) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1117019159478976552) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1071957877524906022) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1745045) (lf 963870384875814966) (lf 1745045) (lf 1745045)) (node (lf 100617327796375) (lf 7822284278442500816950) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 1044931879968833548) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315186360) (lf 127558248497246) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1279055281669750804) (lf 981901273039798283) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 13356277955) (lf 7896161332227578953792) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 999903580947988502) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1116987273641295912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254455284219916) (lf 999876090942701580) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1117024664621465828) (lf 999900283084193824) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695903) (lf 119852807553035) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 1026915279751823404) (lf 62125695672361) (lf 62125695672361)) (node (lf 990909030104334484) (lf 6272559594774731063308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107209818288) (lf 1044949474168406058) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429905047) (lf 1116992772206690358) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 8855401025763917086774) (lf 1581241) (lf 1581241)) (node (lf 122610379350219) (lf 8191291194421656813580) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018049) (lf 8781587035567761784900) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 981902375571374166) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9150566950839874437184) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 8191291199919214952470) (lf 6913040483) (lf 6913040483)) (lf 3178801))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 963875879145439272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 936859781019861066) (lf 14966989007) (lf 14966989007)) (node (lf 893029) (lf 8781650066171335786528) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 136348770959400) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 8486457131592242069548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441649815) (lf 7231799293808627335180) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8781541988576371720240) (lf 1859795) (lf 1859795))) (node (node (lf 14563844233) (lf 125351036928011) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372719) (lf 1008911876090232890) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160135155924) (lf 828747003898052630) (lf 123160135155924) (lf 123160135155924)) (node (lf 3383707) (lf 1044953874362466378) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1008926169741606923) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 9150566961834990714964) (lf 15503843527) (lf 15503843527)) (node (lf 13134604257418382180388) (lf 7969759136447480545306) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473729)))) (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 1117015862219309152) (lf 55528357437477) (lf 55528357437477)) (node (lf 15637979273) (lf 9150611998930776129622) (lf 15637979273) (lf 15637979273)) (node (lf 135805726957799) (lf 8781541976481743814682) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1026940568519524392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 7969786164642314584102) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1080958476085461003) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 8781370831999322030092) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 127556637884486) (lf 16577781975) (lf 16577781975))) (node (node (lf 981871590588432522) (lf 1008911876090232843) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 1035947767908483130) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708973774) (lf 104465953898518) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375389))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1117024657037197323) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 8855473106447699329120) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266164902) (lf 1044926383752790048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 105562176487435) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 999900281473581064) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 8781587019075087368230) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 47830836371475) (lf 1008906381149601846) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 8412580088802280210486) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 972878683977744396) (lf 16711885013) (lf 16711885013)) (node (lf 958525) (lf 972886383914582086) (lf 958525) (lf 958525))) (node (node (lf 1302559) (lf 1008922874092453972) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486457142587358347328) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 7674728322658879438870) (lf 123710025212065) (lf 123710025212065)) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 127554489851942) (lf 5436465227) (lf 5436465227)) (node (lf 16040878251) (lf 936853186835775520) (lf 16040878251) (lf 16040878251))) (node (node (lf 1140957193) (lf 125353386082344) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 7822284272944942678060) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 936849889374634032) (lf 958563) (lf 958563))) (node (node (lf 10134659209) (lf 105557411708939) (lf 10134659209) (lf 10134659209)) (node (lf 33539064422427) (lf 8412724203990356328502) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066955) (lf 855766402504769556) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157561459784024256) (lf 1044946177512521798) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14966841503) (lf 1008923973604081750) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 9150611986836148224064) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 8781650060673777647638) (lf 1876195) (lf 1876195)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1035933474257109032) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 5903588682303826657288) (lf 16040714443) (lf 16040714443)) (node (lf 1941733) (lf 1044926384021225508) (lf 1941733) (lf 1941733))) (node (node (lf 14026940553) (lf 94567328596012) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1044917586317459468) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 8781623053369664536624) (lf 991349) (lf 991349))) (node (node (lf 14564139169) (lf 131948912001035) (lf 14564139169) (lf 14564139169)) (node (lf 105565935550622) (lf 1116998268757737530) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338135) (lf 6493974572352735019030) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 8781650092559614853200) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 7305703371390492999706) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 1080989262411497483) (lf 15369281699) (lf 15369281699)) (node (lf 15638143113) (lf 8412724223781565628506) (lf 15638143113) (lf 15638143113)) (node (lf 135805324288167) (lf 1044953871141240858) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 1026943867054456872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 7969741112153366380552) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 104465954029606) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704425491) (lf 1116987274916986924) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 864791188308705334) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384981) (lf 855775198061051916) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 127556906319946) (lf 2039929) (lf 2039929))) (node (node (lf 1812111373) (lf 1035933474257109003) (lf 1812111373) (lf 1812111373)) (node (lf 1153027620231119008) (lf 1080987063388209210) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008928926440472734) (lf 936849887629803542) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 864785690750451752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436432397) (lf 9150621013826612281444) (lf 5436432397) (lf 5436432397)) (node (lf 15638257893) (lf 7305703374689027883040) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695889) (lf 3892641803) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8486322023603420708908) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623764) (lf 127556100620296) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057660081) (lf 127555698245674) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238822162438) (lf 1026920779659116598) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 8265096208204882935862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040025) (lf 909831587729326092) (lf 2040025) (lf 2040025)) (node (lf 2105565) (lf 972891881472720976) (lf 2105565) (lf 2105565))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8412679173491640680512) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 8191246163922941165590) (lf 123709890896033) (lf 123709890896033)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 116553870164008) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 12752191605) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248810) (lf 7453367399271520305184) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214731785) (lf 126453166161960) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8412580083304722071596) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 7969660049559096819724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 1071957878195994672) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 116557561364538) (lf 12416458903) (lf 12416458903)) (node (lf 11584825526706189451290) (lf 8486529194683838267446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 999920078253867210) (lf 855771900062990356) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 1035945571099918422) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 8043744303011894837332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 855771900465643546) (lf 15504007363) (lf 15504007363)) (lf 3391803))) (node (node (node (lf 9740061023700435124228) (lf 3473779) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90671650296583557193433100) (lf 981901273039798312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125297862) (lf 1044916486537379848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 7969786163542802956324) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252833928) (lf 954857684640038923) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 7305604284502109274124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991351) (lf 111063426596938) (lf 991351) (lf 991351))) (node (node (lf 972878685320429716) (lf 136348770959418) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581121) (lf 1026937269984591930) (lf 1581121) (lf 1581121)) (node (lf 6376087639) (lf 7969714098252183502870) (lf 6376087639) (lf 6376087639)) (lf 3211535)) (node (node (lf 3422904355) (lf 1117012563684425818) (lf 3422904355) (lf 3422904355)) (node (lf 13356277897) (lf 8855473099850629562452) (lf 13356277897) (lf 13356277897)) (node (lf 1044961022799544484) (lf 882806692369694746) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 1117018061242564708) (lf 15369281669) (lf 15369281669)) (node (lf 1044953874094915720) (lf 8855464095949909688410) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135805726941383) (lf 6494001599448057430048) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1035953265466703912) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 855780695350837256) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792661942320) (lf 936849888703545382) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295408787) (lf 864791193073483830) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1026920777309962294) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 7305676342096147333132) (lf 16711885015) (lf 16711885015)) (node (lf 206716307144792) (lf 1071971072872398928) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 4093911061) (lf 1116998268757737483) (lf 4093911061) (lf 4093911061)) (node (lf 4765294659) (lf 1117018059967332410) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1071957876451164182) (lf 53332690018337) (lf 53332690018337)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1008900880973791272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383245) (lf 666609718516678668) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803301) (lf 104465953980448) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302663) (lf 116553870016523) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 954857684640153644) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 5682263784414951669772) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419117745) (lf 7674737340853250474026) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159251) (lf 1035927976698888203) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 7674737324360576057356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 25636552814) (lf 7674737355146901635140) (lf 25636552814) (lf 25636552814))) (node (node (lf 10805829783) (lf 1080980468130512980) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 8265123235300205346880) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191840) (lf 7969903249436533407766) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391789))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 126450682773544) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 114361960931408) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 8781559994178788212768) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 131950724382760) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 7896161321232462676012) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 5682272791614206427148) (lf 122610110881991) (lf 122610110881991)) (node (lf 13651122103079349665842) (lf 127556100948016) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805747849) (lf 119852807700491) (lf 10805747849) (lf 10805747849)) (node (lf 499771) (lf 9150666024534118629430) (lf 499771) (lf 499771)) (node (lf 999919527894007962) (lf 1044931880505704468) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 1071984267951456326) (lf 3449251) (lf 3449251))) (node (node (lf 12953329823) (lf 1080981567642140758) (lf 12953329823) (lf 12953329823)) (node (lf 13893165251) (lf 9150548947436481200212) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1080980466318344232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965201) (lf 6051252706886319079432) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 936849888569327652) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 12416606357) (lf 8855419034664868462636) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061472918) (lf 8781343810401557757964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974951) (lf 15570813112) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 954868683447631936) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 981902372551442490) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 6494001593950499291158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326223)) (node (node (lf 15235063971) (lf 1026943869671735392) (lf 15235063971) (lf 15235063971)) (node (lf 15638143175) (lf 8486484176279750525014) (lf 15638143175) (lf 15638143175)) (node (lf 61029808136231) (lf 972878684917268506) (lf 61029808136231) (lf 61029808136231)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1080987063388209163) (lf 15235113123) (lf 15235113123)) (node (lf 14027366537) (lf 9150593984532266614870) (lf 14027366537) (lf 14027366537)) (node (lf 131407277777123) (lf 7453376403172240179226) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 1080981565829988392) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206673) (lf 1044923083607244808) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 855780697364103206) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 10403111059) (lf 10403111059)) (node (lf 101167016476820) (lf 9150593961442522431532) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526963769431) (lf 7453205258689818394636) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590588432522) (lf 981890277923356683) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744801) (lf 1117010363385823290) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025162911) (lf 8191147084731138834454) (lf 123710025162911) (lf 123710025162911)) (lf 3277079))) (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 1117019159478976523) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 8486529217773582450784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394278) (lf 7674593220167616217120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1117024657037197352) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 891817190964641830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 963870385144250422) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 104465953816588) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315055288) (lf 1071978769453793374) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1279055281669750796) (lf 981901276328181844) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 13624713411) (lf 8043735284817523802176) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 127556100734998) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 864791188308672552) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495254454881517580) (lf 792721503199559712) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16040960227) (lf 127555698163744) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695919) (lf 123154362794024) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 1035922479140782124) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573102740) (lf 6493920523659648335884) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445818464106941382832) (lf 104465954111536) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782145171) (lf 1116992771199516683) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 8781587004781436207116) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248952545) (lf 8781623064364780814404) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966579355) (lf 981902375839809622) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 8486511185782886891584) (lf 15369674949) (lf 15369674949)) (node (lf 6778806339) (lf 8191327228716233981974) (lf 6778806339) (lf 6778806339)) (lf 3244337))) (node (node (node (lf 1122439) (lf 3375473) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 981890277923356712) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 999910175803162698) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 6494001601647080685604) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 8855392013067104190508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631495) (lf 7453160222693544607756) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7969930285327948841008) (lf 1859763) (lf 1859763))) (node (node (lf 14564139157) (lf 125353654517818) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372703) (lf 1026926274868150330) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 855768601662275606) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8781623067663315697738) (lf 3178761) (lf 3178761))) (node (node (lf 15101075617) (lf 1008926172627337306) (lf 15101075617) (lf 15101075617)) (node (lf 15503909063) (lf 8412724220483030745172) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425509) (lf 8191120065332397817882) (lf 128108474425509) (lf 128108474425509)) (lf 3506497)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 10773096719422698307588) (lf 1035953265466703883) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143185) (lf 8855473100950141190230) (lf 15638143185) (lf 15638143185)) (node (lf 131407277777095) (lf 7674755346455666966554) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1035947767908483112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1044925282630533128) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 8191147093527231856678) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1116987273641295879) (lf 14161240211) (lf 14161240211)) (node (lf 1396146124410372118) (lf 8855473077860397006892) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1549304248956297302) (lf 855774098549407756) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214813717) (lf 1026926277217255488) (lf 2214813717) (lf 2214813717)) (node (lf 141300197630113) (lf 1117012562409111610) (lf 141300197630113) (lf 141300197630113)) (node (lf 8265145767599913156766) (lf 882806692101259286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391773))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1117024658312331376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 9150621011627589025888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870067985174806694) (lf 8781397864592202580000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 100064618266664) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 7896026213243641315372) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 127555697967112) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507191877809) (lf 1044953871946547238) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832447049751) (lf 1008906378532012043) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 8855301946572114755638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 999900281742016524) (lf 16711950553) (lf 16711950553)) (node (lf 892989) (lf 999907981678854214) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 1026937272333533268) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8855392024062220468288) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7969876227838769135638) (lf 123710025179345) (lf 123710025179345)) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508196) (lf 1080963973643681832) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 101166881873968) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 999903581619077152) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731789) (lf 125351036780555) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 7896071249239915102252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 972878686393663536) (lf 958515) (lf 958515))) (node (node (lf 12416376981) (lf 105562444922938) (lf 12416376981) (lf 12416376981)) (node (lf 1414163272303001642) (lf 8486511180285328752694) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245066907) (lf 828747003763834900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 8781560015069509140550) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 8855473088855513284672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 1071984264730230806) (lf 15369789635) (lf 15369789635)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 1080969471201902632) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 855760904141242376) (lf 14966972615) (lf 14966972615)) (node (lf 1941677) (lf 855777398694952996) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 864785695515344940) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 8412679162496524402732) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 6272586616372495335436) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 1071984266475061296) (lf 958565) (lf 958565))) (node (node (lf 14564139145) (lf 131950724382778) (lf 14564139145) (lf 14564139145)) (node (lf 105565935485086) (lf 963886874261880890) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690001951) (lf 828750302432985110) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 1071984268622544976) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 1080983764853276683) (lf 2617548835) (lf 2617548835)) (node (lf 14027382981) (lf 8486529211176512684116) (lf 14027382981) (lf 14027382981)) (node (lf 130307497435301) (lf 7674638252865355120666) (lf 130307497435301) (lf 130307497435301)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 1080989264223535204) (lf 11611185285) (lf 11611185285)) (node (lf 1044953874766020804) (lf 8855446081551400173658) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 128108608413863) (lf 6125057710773940551712) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 79174300680324) (lf 3506557) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 1035951066443415592) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1044926382142177288) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 882806693175001126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425477) (lf 100064618299446) (lf 5704425477) (lf 5704425477)) (node (lf 1396180759362191382) (lf 954863182198292534) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15101272279) (lf 1044926382410612748) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583256) (lf 972891881070067792) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4093861909) (lf 1080969472745799744) (lf 4093861909) (lf 4093861909)) (node (lf 1153027620231053472) (lf 1117015860944044090) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1004422578034032798) (lf 972878684648833046) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 954857684640038952) (lf 100617059360931) (lf 100617059360931)) (node (lf 5033730061) (lf 9150666049822886068324) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803303) (lf 7969786161343779700768) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302667) (lf 105562176487464) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8855256905078282829868) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 1071961174046523400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419314385) (lf 972881984525893674) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777044239291965446) (lf 1026920777309929483) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 8412670160794827784246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 936853185493598220) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 127557309022288) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1035944469373550603) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8486466149786613104704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 1044943975268007958) (lf 141302345375905) (lf 141302345375905)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 32438613270563) (lf 119852807700520) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 122058139672670) (lf 6375989323) (lf 6375989323)) (node (lf 130857723052202) (lf 7674728328156437577760) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473609) (lf 131948911853575) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8486367059599694495788) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 8191020978444014092300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 891817191635730480) (lf 811091) (lf 811091))) (node (node (lf 14563942551) (lf 117656804573242) (lf 14563942551) (lf 14563942551)) (node (lf 1414162721943142426) (lf 8855464076158700388406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867162) (lf 828753600833699860) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3285391) (lf 1044953874094030918) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1035945568885194763) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 8412679184486756958292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 7305631313796454940698) (lf 15504007331) (lf 15504007331)) (lf 3440955))) (node (node (node (lf 1188972292932182022) (lf 3506547) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90673421238059478307651620) (lf 1008922871206674472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 6493929528659879837704) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1044931881579446308) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 8265123224305089069100) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 7453178237092054122508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 114361961480272) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684649324680) (lf 954868679756480519) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926223011888) (lf 1035944469373550650) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087631) (lf 8191075027137100775446) (lf 6376087631) (lf 6376087631)) (lf 3244303)) (node (node (lf 11208532131) (lf 1026943867054456839) (lf 11208532131) (lf 11208532131)) (node (lf 14564335815) (lf 9150621005030519259220) (lf 14564335815) (lf 14564335815)) (node (lf 1062975421309026468) (lf 891813891624452122) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1080990363466727526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766020744) (lf 9150612001129799385178) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 135805726941351) (lf 828753601639006240) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1080989262411497512) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7969786148149640167432) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527724592) (lf 972878685722574886) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14295408787) (lf 864791188308672523) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 1035927976698921014) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777879) (lf 7453250294686092181516) (lf 1777879) (lf 1777879)) (node (lf 136905775456473) (lf 999917876880851032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093911053) (lf 1116998270033264704) (lf 4093911053) (lf 4093911053)) (node (lf 5033730115) (lf 1080990361923141690) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 891817189890899990) (lf 53332689952801) (lf 53332689952801)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1026915279751708712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315529741) (lf 720652914045222924) (lf 7315529741) (lf 7315529741)) (node (lf 16175145189) (lf 891813892027105312) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433735) (lf 116557561364520) (lf 1433735) (lf 1433735)) (node (lf 62125695688745) (lf 963864884029112364) (lf 62125695688745) (lf 62125695688745)) (node (lf 990910679573217476) (lf 5903624713299868942348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464107210014928) (lf 7969885246033140170794) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642899) (lf 1035927979182309430) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224209946) (lf 1044943974596919308) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 25636552798) (lf 8781541999571487998020) (lf 25636552798) (lf 25636552798))) (node (node (lf 12819112095) (lf 1117009264881107028) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565910645915652) (lf 8412697187890150195264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9445746397715736690848) (lf 8191264178321450680342) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457325))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 131948912001064) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 936857581996605510) (lf 7449862223) (lf 7449862223)) (node (lf 7584194661) (lf 7969930276531855818784) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 136347495235591) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 8043735273822407524396) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 5903633720499123699724) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1071961176730878000) (lf 2023651) (lf 2023651))) (node (node (lf 12416458901) (lf 119856096297018) (lf 12416458901) (lf 12416458901)) (node (lf 4362575917) (lf 954868679756480570) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 104465953882132) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 8191291228506517274698) (lf 3482023) (lf 3482023))) (node (node (lf 15100813471) (lf 1117010364392734806) (lf 15100813471) (lf 15100813471)) (node (lf 14430036163) (lf 8412697198885266473044) (lf 14430036163) (lf 14430036163)) (node (lf 13134604257418382426180) (lf 828755800259641370) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375425))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 90673421238059478307602444) (lf 1117009263874179112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078771728) (lf 6125039683181291503624) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584210991) (lf 999900283352629284) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 9150566939844758159404) (lf 12013838485) (lf 12013838485)) (node (lf 9076798001593970114710) (lf 6125039685380314759180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 130854635896942) (lf 974935) (lf 974935))) (node (node (lf 6107389979) (lf 963875882433953856) (lf 6107389979) (lf 6107389979)) (node (lf 106115691389105) (lf 1008923970718318650) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 828753600967917590) (lf 123710025195735) (lf 123710025195735)) (lf 3195157)) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 11476983971) (lf 11476983971)) (node (lf 14564253833) (lf 9150566962934502342742) (lf 14564253833) (lf 14564253833)) (node (lf 13208400242012121219142) (lf 999900282681540634) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p35314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf2850d0a103b5436e1d0842686db1bb41b65033853e40ca86cc0f321a9435e3f887fd91161ff286ac08b054a032282ac2df01911fce02f90d48eef02ac82a81328ee702ac3b98777111221e43b387f321ab01cc00483d29f5f3ebc23f50d380d60a9c0645079a0f2076a868c59908fd433e05a82e8a19b1dac3db50cb889a017c1d083d4a193017c1ea50c780be0024039477d8efa02aa862c05f02653eb62cf8faca1871dac40650c18e9e0f6285fc773015540d681a8230a17b1aec17450bb81aa01de02f8076a173017c124803f00e11f1e3b587c6a16f40b403b505981aa092c14d8012a07f0cec19947a98b3e11fa009c05f20b220ec3d4822f0026001c81f505980be1dbc3c49058a16b1aec17350b384ce0b8a823c0190156411c3a847b990761ee23fcc7dd0ff11dd63ba80aa9f5b02ac23f8fad0ee542c684d837c8f0f07dc3c350af892e15a429e502580d64092856c2a906dd42ae84690a9849e1ebc441508d8dda4232853c35f05860df2852c35906ed428e44f87d591221f52850c7850f35427e19c8332a0d3021c072828920d142760f385c0a13721fc3f15099854e08f284bc719212b1cc443e8891111d1ebe43787aea127052c1ca47618ec22072812c2a7204942467eb85a4a11f0dfc1b5508d8dea1c62845c3450605422644f882b912220aa80dc2c906ed1f4e84087d3113a406a43fc88110fd1dee3bd80aaa10f044c18248219042211445248179122205a3b2c3770eca1f4a842c6ff0ada1cfa841c1c506e541468288398a1030bbc1a8505181c6414244dc89d1136405283fc467019141f623985928eb303843ac502b816202dc81547b584b202ac82387b48f6722243d9507b83e617f411a47a590f21e9283cc79b0ed721e43b5507780c202ac82a8138a0eb22743e95073818a0dca817d02f05a13e8636e87311f4221ca838d06d0e7d41be376901520db1cc47d0889aa0d73e3442350398bc21b7481c8846a0d3014c04a505f8106018c0f9905f04b21e8c3d0c88b0f691d6e031905e8eb3021c02480948e9f1fe4055875b0ef901d63d087a90e9e1d643b387f700e9414e3bb80aa80eb414c03a5067873a419605583d50eee418e43c87f2a0c31ea441d87f6a0bf07cc118505d874213441ed505b81fa1d5a82cc071000a04c282bc08d08c203223abc75701551e1643c8784a0ab1e1443c87768eaf1d5c3bc47c98eb21f22829c00907a94146043902a8f0322243c0504f80c200fc06a904d80e240b6055902d0ecd1e1e159806b063208f23abc7570f0e04c281dd03b0f41412e0da8130a09322243d047ef91121fba823c88b0ee941161c1836e831302240c4504386e60aa41cc504181620b8a3d3c78710c21e9a81fc13100e240f63c0903b91121d9a3bfc88b0efd40e644e8872a06f1d643d450358f5202ac3ac877a831b02240c6503383e608ba0c6c107031940c6167902f81561f14816c8890ee540ae0288094a05302c40598372a04f01ac159902583ee08f2811c06b056607dc11f486d8d361d7e3af886c9f1f1bd439e8f8f0e2d4086044818c9f2311bc2cb436d8dea3e421b5c36d01860daa3e8c711067e051417c83328ec71d8c3e8501f8402080c375501d8c761c8a3b0c7611109406e3ef8378a033051419a501782fe069280ac6f50e7d1d7643f875d0fc60dda809c1cf073140461798304a01f07347fe836e9fef1cc42d38ff7111d4036385833d0e4d402e385874506821c9a804c7e706f13f963a08fe4a00f07ec01b47658eca1f7a802c2c91615400e0fc8053043d4006380873e9fff1f7c3e5c89d0f953ff606385949ff707341b84ff986920c127fbc891107d3fd61a28ff3824a0c127f8c7090a423fbe3a28fed868e1c9a40cc88110313fae07883989fd3015c10f4fe7906221143ec4829913a20a27f2c6370e453f8e32187229fc31d743e7831289a7134c40a881f913a207a16cc2e105b203227efc6a10e713f7615782649fb71cec34c889b113a219a7ecc7170b463f5e43f888110813f562f88737097d3f4e380831089fb0eb427e4fd18e861caa000c009000a000422784cf07a604cc7e7c7f51f9b21843c346138c12184c3754fcb8382164a7e4c0bb018200da7e3c65f1f8b1bbc2f28fc38e62212c440889283f707ec0fe86ea9f8311cc0644fbf8dbe1b9427c4fbd88ca3eee0e0858e9f731d143954fb78e0e1ca27dac56b0b4d20d644488349f6702bc05e81ea9f63030c0f54faf8fde3eb6444880a9f57046c10880368b6f0aac34844fd811a11a421744f789fa1b8427b45b58b6e16d439c4fa787de13da2c8c08d074e3e9a2c6c591018a16327d4c1c10b6611942c94fa788c210ba7d2c73106ee223c44887e09f47087410a803689b313a426c81749f4322744464f9f83fe09927cec6ed0e3217847cdc87d109322444244f998e621efc43788949f2f1ba437081c3038a0cca7cac5770a86116439d44818902121c0644f938dda1bd431786771f231c6439e8f8f90f63e3644e889a9f171d0c1a18f898a661c9a0c3c10f030d3e1e7c38beb0a0a30127c3c5070a122f6a38dc6ed0df61c6a7c2c36106ba2daa7c1c36106c62b6224fc49d093e00da7c0c663058e1a7a7bfc2ef1efb0d641a74f7b83fe0ab41224f798ad23dde24b853a888719842214f75858e198c13b4f738456093a38bc6ed0e2d) (ReplayFast.packedGroup 6 0x26528cfc6ed111a41d48cf8968a37746d437a86ed236e425a8dcc87f0e3146de3378363121546d632e81a31402157c8d9c66114421d1c39c51b18b9a194a8cfc08101060d4a0d1c113034604944db8509010a01fc8cf887d0faa201440b84b50db646c43978444a363020404191a0a33f04948cf89b6a35f1c440a291ad8a2a13e27eac3c71fa9068e0d18125136d46ae4f691a78ad614fa8bec081010a123424d854113d921068be88408347469c0d151a986ba25a28d3c59f0a121bd438b91a590f63e3439f5139877211e41dd8a212272283a8d1c6db23430d544b4519f8a121c728cec2af06dd068e28486f50346466e43e87168347044c040807f0f1e068a8ccc7490e71465e41f8841102e21fc25a86d30e2d465623c86610889464e2e885cf006d464624d8554a0ab0b5c82a518fa1360de28c6c2c704f5462e32e8738a30f0204042855f0ac6461a8c4c3450731461e4f69177136d460e042807f0ac226dc1b083632302111422389951216288423b83bb05ba460c36451858b9a17ca84ad0950e2d460e31f8a0ea303021403f8479088945fe040807f06c207640d3517d90fe1c5a8bdc74b0e7145e61778356a2ef12442a05083855e420a8bac0630fee418c81b9053001e08c28b9c08701c60322439c60110b221ca8b8c055012d45be0dc8d82a2db0f548708070a2d706ec0c35169838203c4871488b80c213444458fcf0271459e2e98652a2cb01041ea8e55a1c201ca683cd07087a39528b1c2a906fe42f28b0c1c3020e06120c3c54f030d16fe29885bb8b7e1cd42dd515f821a061283dc0d704960a7c0f9907aa2bb17b41e784090ac213028adc4a10abe15fc2aa5159829213840bd5157820245560dd8184a2a7087c17a8304a23719b488d50fd839a16527a5c5db21f9187630e845108b63d2230ecf5f089e3d2a30cc6190c3a1baa1d8c3b1075e1baa881c051220545461c7873887170e2c39c514f81620da28a6c1ef217240ec117514b85e60c0a85ec0f32179452623783eca28f00ec039514588a221128a1c069039203228a0c771227f204c23f513d86fe0da289dc66b0be144e633591378b9a17c289ac2ab05c544ce15586a905cd43b603490eca263012404b512f80a2025a896c2e305d219cc149512b855207348724fc1839a3f02894c691224f174c32c5125873a0f4a891c687019144863ee87aaa23f03fc0a450ff839201a487f511d88e6443a7e0c2b71f81446e2e68658a23319ac32c47a782661e9c11a40199f9a006288bc0e7012d445683a888ca22707ec10f511189a204e2887c2b70d2144361d283eca217014c04b5109837e0da2883c1f3209208bc882c30d06d141ee135803b20f5440e0718096a2030e741ea50f188c60fb2873c65f20c1437e3f48730a1b7121436450cd8cbe2172864c2b706dd43161ba8368a17f1dac03b507b84b2433403850618e62417e3f48378a0bb3f3482cc76d00e50eae1d583a90dd5413e0db8844a06b01c481e904a9f570adc1b843378e821caa197c32f0dc60cda7bad06107a9227603190349133115486f407580ca01d244bc1b1209d22560908faa8f5311443d44891810a436a447c06520f5222e22b905c911306c4878488180da439a43cc1b1218921be0d8905890cb113c8644863853e417a038c05f00e101ce02f80728bc71bbc2f1422f80c608ba12cc08304b10f5e03283d687ab01941ea43d380ca0f4a1edc06507b50f6603283d8846b018c11a423180c608c2119c063046504e6030813882670184099413580c204d209bc061026d04c60308130888711e422144b98de212e225bc6f1096d12d637884b484bb020c12e4427810a109a38cc6ed0e311c76376871c89671bc4259425b8106096a430c35f1ee9179637785e48bbf1bbc2ef45e18dde178242bc88110ad1f3e44087ce90972204425485d9122223a402c89110091ef644887bc8f1f22443c7475390f21d4a422c889217d1fee444885c8fd722243fd47e98fd61fa23edc7eb0fb51f0e3f587c28f631fac3d847978fd61e5a421c845108520c64228830903b211440e4809908a20223cac8450f2921664378858900f21bc403484d90de21323aac89d0ea9214e44e88528fbb1f74432483d8fba20f2413c7dd104d204e3ee8812907720ec431483990c220e2412c86110491e76430879c8ea3222c3a847ed91161fb23cfc88b0f3d1cc644c87309127225c398488f911e1cc2446c88d0e6121de44a873090eb224c39846dd90ee1b72439c8750db91d5643986dc80331d5400c47538ea600623a8c751003140ce0319032a09703f4030904aa13301ac84c4fdd81163f727f1c7411fc510be046842e8137021c04d423d80d608f2122c06b048909060358240847f01ac11f424380d6090a132c08b04c93e7e0458f9e829301a40a44097810e025a04ac087012902660438098830f02240c34185811206120c5c08903153f963838fe49ef701ac7bd50ff856e41fa87ec5d9006d1efe43787bea1f714743848722a1f302cc3484fbd8b663ef21f6c06d07d943de250855aa1eb19bc14850f38e6a0e4a400c7dd100143c607c8130a1df02240e390e4a1db06f406450eb83ee087a874c3e709f51de6237862e81571de405550e781e6118c06450e581e6438e23280c8a1c31fbc3b350df80be02143a790ca90e321c486ec7eb0fd2)) (q (ReplayFast.packedGroup 6 0x1c62905c35f06f147ee03491faa41310d42188ccca40f0d7c1638fa4a40b1a6c901c75f1105480672a83d2a113422429e51ff885e196a8fec50f104e1dc28fdc06d09ed0c5e07880e319a50c3e18786d5062d47e63ee87baa3ef210c44951f581160abc06451f38962142a8f8c0f901fa32f28f7c10d20411dde0308776a3db016c01b51eb8baa1c3c37551e3853207c41348258a34b1a5c16943698386041c0a442eb838a0abc1b442e585d602cc17251a1a34a1c6a507c6e3141e3fe28c3c2a906e53f462818ef89f0b3e3439d471f86961d1438581e7072a0e641548373039a072438f8b858a663f4238fc1e706961c7c8c34abf88f23f6a507ca0f02261c2c38486f30dc60d240928303157e0d745c28f84a16b08ac74a4f8584160d24397836106c62c545b28abb0a663f4410c8a5316ce08ac2e291e9108e214c30086790c863e125c2cb7d06c22d848f288151f1a15b41b0900116292df61b08b5e957f1b8c1a48303024a283c089870906c60d7485a91e316fa289c55f4b7d8e12283c1a481250dc60c0c3a2836306ba42d48f185990416044c3858219170a0e641c981dd22ae0dcc05c80bf018e22542ca8a270e121cbc37986e1170247a44238f8d0e7e15ac8d08b7c970b044c39782b905ba289c5c08b8523d317142f04b858e5e213c424881d10d247945c286790d35479624785030969478e105872f16de2af410c8b750b8a17848d4c847221f3e3484250b586ba0d8c3a286e306920c0c1058125141e1c2c39786f3216a08648878b7516e617140f385e10732211c16e8f8d23c62de2887c6f30e16283c1a486e30606082c3a2835d06c642d410c91e50e0e0844120870923522dfc0f3910ea3cb1cbc58d8b1d03ce17141cc85e105ba211c5908f8d23c719e439e51a9822646a285ac745158614cc0f38fd1072a0e6415483730162073485a85baa353123c10583490e5e084410c8241221e079c52c8b91045617142f08847109e3e34429881d0e7e180c26584b4a21f1d141ca839905520b741b980c5039a072488791a914b22e5411591df8cf23a928dbc60110a6211a8d4c533230e3f42513c48f144d4686216855c8e5b1cbc39690398b8a40e2507c35d141d2c7e42188a4944f140c84284b510322282507c707141e04945bb4a0f8dc63fe450787091706123c3858b1f022612d440a8f8d20021c245c186e10ace15d42b68b8d1726157c2ab874322ae14bc2de4a0f944e2e84385850106c22da43a283470e56283c5c981e7072a0e641548373039a07248c3c5bf082605e2513c6e30e2a289c5bb850917260d841b18b69158e0d140f3874b06060e6410c82dd20d21914698819f1c8d289e3718a26941f1b8c5078ba10a122ddc513c3611fea2da2507c7091706140c5bb8125141d28862b18738941f1b8c182834706c22da2500c56322f5275e2b184be936f1c2c31e87410e4926562508556927b04040c241a38346289c49e91a9136e1d0c8f18995140126de49e89d7136e28848f1879500fe02040d381cf1062265450091872375275e3ca807f0102069c0e7883123c626545009187237646da4dbc93d106220243ca8081010a01fc0d381cf136e265450091870b8211dc22249958f2a26524dbc93d1012477c0d18533144d24f68d089b70de224f48d48892927b22940d18a27127a280450789d70e8246de3308a2093af068c51390fb13ad283e0d18a270c82190c507865f144126560d18a27010201fc0d48113132a25a63718ff8927b22948db872f0fb2068c51380810e860d2439389690e16420449e51b78346289c8f281a3144e14844ebd08513ad46868d091b70346289c3328661141e28842e6863d078e17c28d0d1a911261f648d4808101061b3c8d051b78cba19b450786ef236e224a8d9c6652365479e25f86e50be147962998a00a3c7068c29a8a26a3c3126c25f51dfa30228028eec35906a5476e2398690932b068c513917f1fde26528ecc6f110ed475e8df84b8a3ab19c436451d390ee1d7c34f51858c7a46128e8c6e70bed46fe40e8892a37b1d0c39c51838ac2126c26041a38346242e43e908c8347242c50786650346460c50087471056461c8d5c66b0e71460e0d1866b23061bb442e87390e9246f28c1c82b100a1bb404080850e6a460c42e41a3905620144858a0f0dda02040428a210cbe068c39b8735230e21745009183a30646aa0d1ca21034628044858a0f0cbe20148c0517d902e21242ef86d70965068e4858a0f1442197c40281a3010a01fc8be89b723670eec223517d905645f429184c08a8715d42a1513989361312485c66d211a21f4415890b1402461c43f86ed236646fc43a49ed84320c22485d08d10fa20ac40281a313da26dc336890b077244e43308a210b9a473e31f85f0a273021403f84452302288431f9138a39b0d14185490ba11a21f4402866d010a01fc2218447144219a431f890b0b9a472e10c85f293db0204042917d234e27b42b083c7098947263888332a38f0f1c8e2c4990985470e2b685070b4947061e384c6a3771d1c24285c0a36b1264260430785e60c1a0d1c113010201fc8da872f034606a28d1c711028a0cca0d1c78d20ea46d439780810106068c4f680851052468c2a051b5a352044c376808100fe467e44987950351068e8dd91b5034628042af919f237f1ce43a591bd86c2) (q (ReplayFast.packedGroup 6 0x212c435495b811a022c33b895a929302e4016823d068a28a44a488e512cf08ac751495b8cde195a4aad26111a1246e38384258e8a1c92146c8470e0608ac4298600832f006493b896f12360d140cb8113024a255493089670cbe271c4ba8745084a49044b1895b23ca206c426875f051a082c906896b0e0e18ec392428d810e022c14682b913cf11e434f49c7a4c2259c4aa80870116271c105866f0525065e00c927712de246c1a2808701120c1418586e3041608644b3865f13ce27d44ba86fb032e425a4fac7450a5a1c9a4f3c01924ee25bc4b3891b068a25544e3825712e9271e32f86fb07763e6a476c3c70839006600c80b9068a23b405b808701260dcc69348e988623a5a212c3450e8a4a3200cc345084a1d2c00c8f890d6b02ec05c808d01161b7c3839284803300641a28915011a021c04580890126446c35a89c713e91ad650e80b9016e021c017801d2472270c1e78373077634ca212c019084a0d14474923913ea1ad448a49c782fe33c2498c6350be124ae2f986e7060523a61a28019084a0234045911b11ca270c48a802f003a00b450e83cf043e0eec1068e7a911308342f24425925622241a28425248202ec05b8089138e163c4744425868a1092495c345125610967f88424925722241a28931248224aa498d241138d24ae2b589cc924f147492448ff91fe33a42188ce491ff10d421b8dac91571c1c392488989920d1405d80b9016e22242c7837311563bea474c17f1bfd22ae2b6857513cd22261a284c9084b109412bc74504ad109605d80b7011a022437085950ab909be8fb85a484af14d439341178a32492200cc345029e023437688e906b623fc137924b126241bc49180191256456c49386f90a0a425200cc923249622ac1ad86ed010e01f4045808902fe1cc44468797105245dc049842519de33740d481a704ae045c08a8019111141be91c892b0d6b05fc0438089250509be1a288e911fe41bc91c86b504de28044f3511583ce05d2137c6ed010e022c044817f05de0d6c6ef8cf104de445235ac8e905de0d6c376865d24a223fc837923913ce079c39b8733068a02e405683990a4e170435a82e6a52321f438c528f83ce0e62837c8e911fe0d14837874b068a4a3605c80b706e64a2e0f38394a5133e3439e52878dae0c2c08984b6a0df024c4d6808d010e00bc00e808b223627f41e783bb1a5133ee40e84b2934f19c439c48ff91d20d6c3768345029e23fc4d3924b12461cc444692390f2e20a4495817f215e249c8378087011214540498cfaa0df140404981a9034e044c4f5c1cf02e9269e47f859911d20d6c376834513d6199c398885d0fb621f4943871b0a0e268c83789a702fe4202837c08d01121284837855ca50f053c1a288e911fe1bb41ad89eb0cce22347c687310fb60bbc37d835102fe48e49439085138d4a1e91c8599017602dc046808b0a2a164c7df873d0cee196a942c6590cb619ac34849eb811a021c0458089223626cc91c89eb02fe4a0e0498cf091ff23a41ad86ed011a022c28488ff0df61c5c43e887b10ba3e3432e8657250319dc39e48ff8a121bb447f527f8d0a1b02482c08d0116446a47fd24b11ef217443e871c91d323a447f88f691f7147c27c48f78df623dc1ae92810dda49ec42e887d06ba1bec93f871702fe141448288faa5031bb4284871710fa49ec42e48ff868a48e447f80b9016e02240bf83731be549fe376925ba4b61cc293dc08d011649ea93ed1970b4949ee332911b12114986043808b0cea498293cc523097d49de043808b05ba49a293ac737052149ce37d8718a4e31c34874526f8ac614448da526d8df61bdc49f4d2184da09a4690524d817602dc0468089249a16542ac4d0f9a1e09ac73950978dda425a91dc373072d48e604680890ac2126c2ad414f817202dc1b9814e9aa304a4189414f829e021c044923b1be6052c91c46078c0e1baa0a7c155029e3542935c8770ebe1a62934c673052121b64368876a4cf21dc42685dea4cb0a44931c0b9015a0ba2930c2190525497e37d82ef0626495438c5257a0da1cf2482c08d11fe456c482523b810e022491d4d55a47237ca6a8c087011235546a8523d8df6495a6aad23d1aaa0654680525d8faa1f327f0cfe1114135466a88dd4a4b71f6c84052598c72454414582e6a4af0c4c38b92558ec6221a929c81d110a1c6a928c17f222b44541a8524b811a022c333924aa0df159c837524f8ad614f2926c08d011243da925d11b1271269e4d3850913cd1d863b084b4a4931c243935247a252195a922c0b9015a0b9a921c75f10ed46fe8df84b29a9f1bb484a41979a9e33240cb8cf09a9f06840cc8d4ea4831c2429087450e4d48fe91e8d519aa2066c679523d831e0644665523b9be6349c0ca8d5ea473349c0c88e3ca46f0ab40ff823ea46b0a9c9194207840a081c375523383ee08fa918c5950162122a917c45507420f6c86bd0d7084d0ea61d484990c6a0f3a916c5b10b2948ae079848aa45303bc1c482e2a44f11641d085fd07b548962fe83d8a44703f43bb5221810a115c4224c6d81a2036c636420f849207bc107521f82420c2a69ac431087a34d2141c0e50506025290ec1c50309486e37e873ca43303bc90bc1bf01914856077921383820322908c2a50502483e0fc8264a41b197c8f4489b913621ea7cdc5e51f36) (ReplayFast.packedGroup 6 0x3eae0e68faaa30b19c48c251b18cda46c297ac60b25e9045e3a18116a4f719a493d4187838e061a7cfc2ad1f3d4cfe2fe8074a67b11e42d1533b8cde19b448353398a4616e299bc1f704794cd628f84f6a667083433391e8a6630a9c121532f896204623b9c773000600449004389871207aa996c1f704814cae2e6866d0be54ca606b8074a64f1ba419a53258ece01ca991c39d07ad447e88f817aa2db039c04c4075a2da01d25bec35d16f94c862b184c0a63f03cc07785baa63b1c3c2e58624a63703ac17453198e2213bc19a531787762fda7c8c4e71f214c5632f85e5262725ac34d53118b4211fa898c0e122614c3e14085ed261b07e410f530b8936155a984c1c712794c1e2eb80369f0b1bd47c253058e921b12841c31b21054a8623592a0a6071d041a48724a6030b8c33982e8a5ff1d1c959432d811a01a41968325203e1bac1da8036a5fb18a4312832d0e1a052297dc1c906e14be633c873d11421f3c42b92f786221b6430051b78b8a483433c91b6a5eb1b7c372901f25e70a9c11f474f8102019426581b70e9e4492978c6650bbd24fe37b85c5127e1c62977d2ef1352141c4d052ef8a1214144e452ed8cca3e72511c5fd14451e0e09987830efe0462975c83f0b514ac60f792b0a5d31a1431452e78aa24082972c5af0b294b8e0d880db0eed4b8625586eaa5bf47ec4e452dd80d201b427b80c1017a460c2c952db8ace226a96cc37925af1f8c96ac87f21194b4e1be85a910861f9a968c06902ed4b3e0dc92cd89a204ca965c08303e61d42964c06902e54b1e036806b0e1a18aa962c75f0fd21a6c39783768bff19e42ff52c38cf2486a960c6f90e2d4afe06b824b053621143bb8767000a01c295ec4d104962302949d29311814aee26889c8a57307cc44e475b853e1d6a8a6c24922994ade4bc82c713714ad612a8f7e9137226c84652b38ce61ce2958c24719c94abe0d881daa55b02fc05782e89f0b1c5c7c2887aa5571fd48318fcd20a6003409952a98b9617ca650c6e50dbe13ea64bcca1192d4a9e0ec899a8c5b17142ef46298c5a1b7c3144ec984963b22952c6f50e754a8e2648594a54315442c95223836a488a94fc5610e714a7640b883f0b4945b600b800722d94a6e3338888a52f0b741cc4f0b8a6a3c2a941d28311750d0638583410849490633a87389e174904785526d891e12ca785cf0b06923c7a785cf0b08ee01b4033926d118e107c321847911b149b694d83470e8a1c9c38386e324924a647fa929724a249b42819282a53701a403383491f6605e294cc70b067a38b294bc06b24823a8294ac2c906f945961ce9164a52725fc16489da993f091c1248c9ea51b1f1c16851f7818202f403680690b2a47dc2c95283936a08ac490526d925a08ac4ff524b925a27fc11588c69e170d2429a924100d201b427b806b1e3e3c647858d991d42133c92587070e1649464ea892504562302925cf1f00da3c2c0348d99099e13dc05f87270e523f8c3a289db12fe42f446082c91da1490606080bd00da01a42ca85930e1247de25084faa24f019c65450f19e1617f4793509586ee41be3f488a69943091c6504fa185020b8a73dc06b00ce324c742824d1cd139c612582491ce138e633a821923a20c0a716c06b00d20bcc19a4dad8b9618aa3f9c76d0fea1fca699c64f0ca21892674d03d026d339614d889c80eb01d411842098dca1ba41044cdd83de288e1518230942f174c32d4a038c2e48ca4face39049638b24eec68d0ba618924ecc3a7085d271e14e80d120a526f680f823c827306d407e813892eb01840dc877a92df0ed437546c78aa213f2361c6c30e661b1a4adc10b09d605224aac8190fc5252632586ea928701ac11f802d019124fe43e88490bbd24e638886ea92631074878842092470cec80844af8dae12bc2f148b186c622c2465c5cb1261230e404884e917f173412f8654916319a4049887390ee201c224411f85ee047c184472d87860f2c01b46dd8cce0d7c10682c304fd1ad6293918284af015404d424f811a022c8934197832e00641a2894910e6093c36e86b504ad1b76043808b0cba197c149821911a1095e1a289490e8a1c9c12788b111aa1c0c0cb82ef0032255446a86ef0b8a249c29785291186232c45f848f1f421b74396881d04164794089830a849f0d1400c8197129221cc3a2824f127e095c49c89430b8a197c90685df04160c0c37183bb0e4e14a44914943868a00640cb894910e6093c12b89390cbe256c3a2884910d20d1405c80b706e60e4c38fc2b90d35095e9308018849f093c4a480b9068a02ec05b924113b2095c38f83730b2a280c2b68efa849f00641158703011a021c045866f0cb20a4414986570b860ae410586770c02216c3d8824e90e71d1493b808d0116250c46e8a2305de08ac3819261142e1bbc2e2866f0d6a195c39386770a3a14a443989dd091e26f24a4c01924ee25249308644929302e4016823d003249dc1a28949128623744b38a22929300640468087011625244b7911b0cde196446882910526195c2e1865f0572082c33b869b12d617824b7d26d003225bc38c887d10920234043808b223619bc32c8a110526170c32f820b0bc125be05c802d047a00641a2808d0116259c88d896f0cbe24e24b7c95b011a021c045911b0cde24e414882930572082c34d920d12d7)))) (q (q (ReplayFast.packedGroup 6 0x326e0d887769913326c6448e711cd1532e1618274a9930cd408586eaa98f1c449b054c58cb21a2413254c385ea0bdc01b48f78dda23daa5fc2f9297d53060e58178a96f2c1c2b58afe993752dc64d54bf85f600da755cedd196a092c75554bd856a08fa95fc063257d52ee77b85a11c792ffe2b68bfea1470d6439f90a306a552e608f830905ea00daa52d001294a1cfaa5bc24d048e324aa5ac56d113552ce6578ed32963092c75154af8e22129417d86eaa95b08648c254ab8ace4dcaa54c219052940663889018a94f051419754a58dfa2d6a64dce851ce2326a3b9c0650ee5528e77d85391be552863e788a0a93f040c08286eaa93b042437554798dea51e2a4dc6330e0e18aaa4cc1c10b29525e0df836ea92b25842b68956a9270bbc7e9c22b1fa5524608484faa91f2a6c1158c2ea91b19846a7548b85560ba2a44c661212d4dce9b992a4957f28ac4a28a090e02198455f5487803600a4033806d290b0f3c20c5483803600a4033806d079e1072a40c15d083151fe37e8c10a29f02cc8a7547d8e1e189aa3dc531237550bea17888ca8f31bfc3808b46a8ef41bc39e54758e0e1d0c297901ca1131bfc2ba849721121ceaa39c0b50b2d41b683692c2a8e3227c39e53e786be4f9aa37c50717ad4fce38686eb260f17549834821a7e600da26ac82109a951b636d853ca8d7141c2848adca8d3144c8da47558eaa211aa33c7bd0fc1519625185d527d53dce25191ea8ec31d8438e47b190a21ec47b95289a512219aa31c0ab107215f2a30c33d0c763edaa2fc6ff092e15d4a2ed0890e7d516e425920ca85b0b0c53b53c18c8650b287dc63b21f5482e3a0870b067a4f0286fc35f21be482a7f1c7090a3a3f8aa2cc05721d5515e1058302a8ab1474394545384fa1f0c428487190e21a7aa28c22b0c01513e235858ea89b00d4255544b95a20834533544987620fb2a23d3790bc9511627c84fb08de164aa21c2b5137951062518fa2a87f190487d543d858e0b14531540b8cc619e4a05543b858e0b1453354398c8250b2a1bc2c50d3550d61058252a867128c3755431867a4042a17c8290a7950b629a834b86963ee2a15c56d26d950a61648a3aa84f0b2452054258e5a17c2a11c3430e515086163869a8beb0f2c2fa541f858e0b14534541d91062164300541b8b9650528e7c671239d506615a823ca82f0cfc8d1541587ce4e5aa09c671273d504633885f8a81f201c40d524f8922493aa06c6fb0dee2ce2a05c2c527f55026386859309ce11cc31752f98e024be2a03c14b1f4d50161618376a80711ac2ca5401891e46fa82dc06120b54ffe7898f05086e34ba84ad0950e794ff62ba92a4a7f748148464f858ada141c7c253f98da21cf29fbc5351f6d4fd633b869aa53b140c94e538b8ad64e2a9f9c70f0bae1baa9f8c5750ad6301a9f7c57518014fb633885cb0c6217c29f5c70d0dd540263ca9008a7d30de48379000a7cf0b0c7d253e597ce2b849998a76a60b19cc98253e38eba1c629f0c67705721b129c3d38709e94f7e333885c99f733ec42753dd8922123c5ff4f799ef21c5a9edc665077646fa9ecc3bb22f94f5e1068f9ca7ab1d04321872aa7a714245a653d1909647a29e7c4850b7d4f3632185350e551d562478754a7474e8c42753cb8ada1cea9e4c5c50dee3e729e3c1d906f94f163878334a6af15b49ab51bf8de246fa9e1c711028a13e29e0c6370e4923ee388814511f54efe38683e709e94ef625084f48bc7111c46185e2a7771bdc38c53b980a6026a9dbc677270125be1d9896ea76b14142848c00a76703cc17153b1890a1afa9d7c48d09694eb67cc827ca757024c4498809088d4ea631f85f2a74f076483053a585720a3a9d1c81d09714e8631c8628a73f172c31885f2a73b118423686c4a737199449f529d8ada4a748f253999856140c60653978e1a18929cac6f50dfa30d27e1cfc30bc14e4e15b86c49ef321f44158f78a7231c34317538f8dfe15d4838538d818a0dc2420c8410b494e2e2b68bfa93b728142b689daa71307141b753878dca18929c2c4a3006d42c68588716a707051499a53818e021cf29bfc70d09e94df67f39176a6f712dc9bcc81d109d4dde1da83a70be14dd69b69373a5aa22829b8c4a5006d4dbe37286df09e94d9631985cb26c94db637e86790e754dae906869b048e18029b4c7090a3a13d29b3c0f305d14d963838624a6c73b34718859f1da14d8625286eaa6bf3e34800535d8a1212e29add11f02f14d665ca920d17250dee86f837a9faf3f5c38e5357a10a2c7c2d253558c76189a4aac95523c94d4e0ec918f0e354d460dd80c8a60b0b74982490b90ba242a9a7c65f0e614d3637a9096a69708ac855534987f218bc32253478dfa08ac97c532f837607aa8d0c7012341457602d915ca2b3072c8ac52cb808a4cba690c0d926211d3e22d874e8bff1bf42ff47f381b21fca687cd211a1d271e03f89c6a34b037c8d2523188ca48c2445c1b91115226606c8898871303bc1c4501786ba405a916c0632595083e01f820ea44b11749125219855248628b7c1c12459150e24b85429db745bc76d51818cc2460286dc74721b51ea606e87a8a68b1164213489188aa2242447c2a1111d49e62b19278a61f016c98752a1838e4a829a1c1c725cd4b7693792dca6831d2494b48bf8cde22fa636c0d718d9) (ReplayFast.packedGroup 6 0x4f0218ac06100c60c52ab0c673051d557e15a8242aabb05140bc528d81ae4a34038555b8ad2169228cc7430a3151563849454aaaf530caab8036aab3158c24287472671555e08d83048ec3123c2828760aa030cec179950126515556092852b0985554e235842eaaa30d841bc554f8dd21b8c27c496b8d3225ac978554d8ba6189a9ced39d0d0e194aaa5c8591145552633b9304aa8f129427d506ba58641ac906554586724042aa1c21913a155061ae885ca9bb1bb41ae890aa81f0ce48a5439785ba1d241cb534580b653ba994c33b29b93b5e7f3853c8f77140c221940f24d91dd62828ed70e3910ce2fe8f0c869b0a6c994425b8cba194a005c69701be0a84226808100161dd440087dd0f424d14341825b086614e437e834d20e1002e3dd877d00160962822c1bf208954fe02f904caa7b06e426694e8aa77116c8925539889e133c89250e381da019c0e690e2aa6f022c15680c8aa6311541d083d2a937041c9a1543f870e1ce2888c1b922214f5e0738461012e008c21753c18b9a1952985c56126154aee06b8070a52340dc11a524ba0de535a901c02913363c2c384856d12fd272693689c90b5142be0368069266a2492753ceff0bfa3bca6dcc4230ca5362e0bf90ae9413171497649ff8a56460a4e4c3b908ee10624e2c0290ada15ac4e2498b878e473a4b0c509108124b69018718920301ac03486e70dbe0cd2463c6791b7100a6463802914124a6449680291412190c9818901125a00a45048fe313923c2c05f80bd00da01ac034870706e2492c75384d11b012406496802927822822014c901131625841ac802893f313449004029925a00a431f89f91b1627fc37b871910fe1bb43328874a3970bbc1884901925a00a431f89f90cca24043398d8b13fe171437b80af00363e74105809729cd24066c589ff125a00a431f89f90b8a1bdc480866727ad00a66c589ff0dee00a494849a98ce61d2416e86c0805300a4498d2db00da01a499a4029902e24b401489f90b9a472a014c8491b1627fc95d8d8b13fe1714033802912624bc41dd852b13514aee2e2884907724bc28e5c9c9239e0ee41e389a925de49b26c5cd8b12593b5e43e881724d9362e036806b0c7253b43144a058e1e38b2496cd8b1dae01b4035892d14121c1c2e9862a925b4aec49691cb14094aee6c58ed700da01ac2e993f09b173b5c6c5860d257624b419d8e2ca577281476b863b1412472e8e589f90cbe362c33b86fb0e32220c3af869b0592262c1a28a051b1619dc32f871911061d7c34c84770d360ae4036806b00ce32241058f9b077210642808f8ea3973b5c31a8ed7257628242e58d8b0cee281496f866d2396240295dc5cb00da01aca4d4ed79b16030405f86909b17362c5028ed714123c2ca9889ff0cf21d1403680692a6e27e4320943f1b9e4aec7ae5537aa6227fca9ac6fd2a6719e4961936b8b8a197c44f88a11146212442b875f26d554c6036806b0c7618a276bca051dae3bbc4ff52df858a198c9fd4ed780d601b437a908d10f63e343e585d327222724317870f1b161cfc4b0892d017e02f403682ef06e60c4c26883451de5362e50280bf015e262c17482c91b1601ac03686290c762824846887b1f1a3b5c2e9892d0e1e18ba6c5ca05131602bc05f82e913fe362c5048eef8dee1c6443d8ed59f1a4b0a6c5c2c91dde01b40348f0b0ace19e47728ed51b16134439092de9ddf01b40358eef1dc617f47484ed7861a02fc05e806d00d601a42e9939113920dc48008ed709a2360aa97c3c7119554b626492ef137e140c504552b8c4252f28dbc6fd236d1fce22787f2a34b0a748d245198e12146230ec5670c394d8633593609d6b157c75a42138cea084a8f0c56123c13e2e3858f8a8eaf01843ab5107853e441a955c06125553dd62fe8f75144554a60d894e8aa4f010403952018fe63f3443c8015000a4802911c08124454f7e37793deaa4b168ca91cb1f0e7d5486377885c8a331464391551f90921792a8ec2c91f49546e0929518a0ff03c483f55198a4e4c828c7d18f0e31545e1559214aa2b07642d255138ad64002a63c6551f3e18ba9e1d4bf298d04f609e8334a39305149e186e92391544637086e30221543e2e783c50be1543638884faaa171b9c36f8332a8ff1bd4a3f5509892212daa83c1cd06dd4fc6387862a8427174410985f297ff4fc45ff8c18aa0b328c1258e94aa073a541248ca2a8671c44a19550183ee4062a7fc2f323d53ad62bf899484db3a04698826d1d6953f61348376a7530f1424e84c4a6c31a1432a4eb18daa1cfa737c70d26c1346e33893a89a1f343c7588d1b04e239baa77c08d29dd53ee2328594a9f302b405c82e29273128449c54f1818e53c2a7bc2a5055619529cfc5cd0ce24e7c34294f5a4221952a79c05b0be149fe338863124fd41060619040a9e302d417154ef874e00daa76c67706d953ae53b822b17d153a607c8132a9cf0b7414a54e5856e0dca30ec4570c39538e1d9842ea8835104a6854cb86be532aa20d4c7288150161af9404a9c332ac767824b1d3d51ce0589472a9bf19dc32a547f8dfe51faa6ec14520324724a6dc2b3047d500ea01855aa9b3134491154d786b20de2a6ac5cd0ce246c432c81f92989534e1ac9080a9a30bcc49c54cf86b64202a66c70f297e1baa7f0c66904fd39c63808fe12001)) (q (ReplayFast.packedGroup 6 0x594e1868327209632eab28c06f2c95593e0aa8cc8ac9b056c66450d985360a7c66390d919894b9623392e4ac9705ecb24c31b1995591e1fc8cd8ac8b0924664831d198547b61d591ecac87332418e8cbaac831034904563f816602d43485583852e0a6414d829d198a330cac18cdaac73019466380df049a00fc03887670fde4124b1c8cc3053607bc847822f19b60c34239846d19ae33449109531037206dc2648cbb06d232f2b1cccc701be093401f80710ee2204c3b787c90ece1fbcb1c85fb2c76336c239846d19ae3344a9884d1099632ecb1ec15719a958ee663824d01be0a7434b923705a209a466256398896037c8658cd108da336c34b856f8ade11fab1bc37f199158d60a48cbaac6707dc1008308a107116c8418cd6ac6303640384e558566332a42fc31d199115be22e886521960f6472a8cd10ade217c66b562fa66e33028fcc2a104b247e4341562d8632332295cc083257158ae1869629998a0bac65e5627810602146628cd108c247d2b12c1691991588e2098cd8ac43092c66c8c6b1022104c6694811854617f422e80df0d2e423c6358cc902de05a466a8cbf26222044b0fc83b0d0554fe66a912182de3322847c0df0546092c99f508388aa113c6688cd3011a438a7bac60f19b1256e0a4895b0212186242fc44f2106217c83183d50736005c1ce8f751999420e14e8697089e1a0a7baccd9053a1a5c22795850aa2153465e915d036a33046658cbb1eea330c2fe82470d0644841184f7581be0c9c4478cc89cab0e84668839d199a0024008839b19b20a7434b80df089e01943be877b10261f743dc86830bf617f46618e5519ae56142a6915d1982478c91b8cc49cab037c34b847f053a166c3d48cd5197e332c0b582b318d648cca9f824d1981223eb0f81ad035e06cc65e8cd719960da427484f1111e56c4661488f86d213bc8418cc5199e056463584c9111e539466d488f911e48940048e54911f11742fe81f31eea0f5412587f7198e40dc447830d211e332ab0fc155197d46b60ac8cc88c1b17f41ce845d07b5181e306860689c712648d644db89c6136c3754d7789ce13b480f4d739ae6166c6bb561d959a2b4c2848adaac3711443bb4d61ac32358421b8cd2ac3310f42188cd0ac2f06c42678136a623113c988561580b60f3a861c0d908fe430c0395613a46e48d414952d386c24b4ab08c7072a9b1a14aa6560f8eee4aacb06c01507a53a067408ea3049232baacad331249b55c48d249f99d3a387c7508d7f1d32324c22889f89a4b077c2dd4c719a4a56546384c87838e151c0c449f593ea321a6aec593249a032263acd5d18ea092c6ac560b8cd209f2b04c66b29ee1a2436056078a8a5612b02c21526554fae24c93ea939b1fa4852430786760c1a4d6c08d011644624d1c9a30a0a14244e649a39346141c4d65603891e141425a4a218e8e2882b00c523237547062b18523238143d6043808b21e957fe1a49454abfb157c39c55fb8cde093a7f3cfe70a81285e046808b142d57e637186e70c4957de32f89051439481e3319206abeb021c0459268abe702e4af8c0b706dd57be24b853c86f70d740ec837a9a1f021c0458d0eabdb1654af5c55f0ab54a1605d80b9011a022c94255e98dc60c0aaf3c29301ca025aa3bd47729ad21b6376886cabcb0d8c42e55e38b721cdc35f55e18cbe1a6aaefc5170afe16e2aeed2770031576e07c81b902653eee2a88fbaabb30e047d555d78cbe3e6a461c6650892230c2f2485b8ec6216aaeac7ef1045574e8709530aba30f4427a55cf8ece01c2ae6c5c524cd572e06c9526ab934bbc4ef48738cca21caae3c4890d9157161f584f6ab870f9c9c855c18e020d7492b55bf8cde56f62e98654a8a31c0ca2855bbaabe4cc436055b9867a26daadbc10126854e961ac8f7f06ee09549d255b586b23e92ad9c2b3204e08f41008302ab630acc4de55afa93e00da8cdd3090aa9134e1e884d2a2fb45f48cd55ad8dd618bc80f82b3064208f2ad5c0510135545e17a8302a78719d410c92a8a4ab19d42f94e91a78600da73bc4732a2d39b637d8c9724aa423264bc22b2395323e7368c97191d39b6736824b049239da736ce6d049a3a42ad4ca3705922b9aad3cad725862b62ad2c05f01ae0a6405547c7aafe09343e355a38df215a47ec44d5891e1bfc842856d0a0613528d7c499235d568693785630a22567e02c84be89a749b424784d2a6c30bbc1a751a58ba64d8286fc00901b201c43b888130ede1f242298697234a0b44690843b21bd567608081050aad566e3429166a0ff022c158907e9bd3020c0408de8a67f117499f5599819a01c23b2c7651efd565e378885c925b24b434f55958496345aac9c301073155fe01f957eab2300fc039558f868a05e2ac6c0fd026556262e6866d2b11562e34782630ca95626a7b90e4840f081c132558788d615444ec558588d62762ac1c1ff0c2208fa3e3c7c7059d560630586eaaaff0934038557d899e142aabdc3a108aa0f52abcc10b029133be041808119dd55de229845d1a7942860d890a1026155d63a185c0aae7172c31985f2aae307fc156823caadf03ac15382e8aadb309c5f78509186955ae23483ad07d955a6875956785e60ce402b8304aacb004400b889ca58b19e496182c911464b1445355638556433c2db45a388be114c2d153c18cda) (q (ReplayFast.packedGroup 6 0x13cc65d81b92d2d4bd6ab591ff99a247fc66c52bb83663eb28ffc3f32411419e229845d08b2334c6678cd1011a22023a7c45d0bfa0f52100c24b2575011e66782010bf617f466c8cc3082a48d466a8cc1008e0cb633c87a88403167c0d981cf0ace333c1ce844f259a11dc26c83d50fea418c41c880d0f52336420a8cd50b76132c2be867f0a6e419c3a789cb197a063427b405d811a1364235805d218a595202ec08d08d659cc66d8ccf199a11dc26c8c6b083659fc2fd85fd198648d415390d325ea330402e9237266208fc6628031006a08048ff832d197559fe22792cd22c959ce2358ccf199a11dc26c82ab2caa106c35484d908d60aacb2a8c6b089e4b34b3985fb22c959ce88e8ccaa18f136489e50c58552332a7d7c0d500e502ae22e80ab037206cc6658cbb197e0aa4b1b90c50bf63eba862c2a908ba43147d7c0ef259a0ba40ab869319aa132c2cd8faf07b143162fe8cc3064e4cc2055d2cd08ba01941508083015621143be8fcd0ece1fe4b3990c70bfa330c91a933119820c3401f8071218a32ec268960d2221431e04182a108ba0194966877d0ff221143b390c6ace70194966877d0ff221143b385fb218f431c4325067a59a0194b12840d197e33340d99066a5570a8412c51f1a256332a82ed2ab07a5217e267960e904f5a042e044d9a0ba334c26c84512cfd136682e8cd3259a136466181ad2ce632fcb428ccb039207140e68cbb197a47c466b859f10be335426687770266064c151878b1026209c3d4850f0a161984acb86f528e1217eb36968519b2417442f8ccf09b2330cb4a8cdb07e63334b4c829f198a193c6b0569990be333c1f98ccd20ba334c96684d91986018c0d69697a0a61daca935695a0ba334c966885f199e13646618063035a0a8c829876b2d27549c1f98ccca59b036406e92ccacf7225c6355675a4123342436c3f319b1217eb3d885f09a259fa42fd05d19a659cc65f844f01ba4804635953f2cea133c82e8cd3089e13646618063035a03742d0885f0f161e143fc8813104e1e6c1e992252622143c0ed80110cc20d84829829b10d9417682e8cd890bf217c665505da0ba104c635505d99b2332c0df81c9038a073465f8cbb23e2335c06a840507f23334667804120ba4b3ab48d03d00ed5a3e14f8cc7242233123b2c3590ec95a160409684ad1b174c3278626ad171d9c03b56898c9e3342b40c7370d9158ce06d80d7259b32fcb128c6a90bf06b40e481c5039a32ec8f892cd19ad136626c885f2c651366b4084d8ad0f185c11f44d999761364b3a5681a2425a02b3accbf2ce706fc66544d998d6136401f96731981136626c80d52cea40d4b42ccbd038a332ab40d62502ea5a04b1944d9ad0a1362896c78b0ff20f6226cc0c304865994061823d016244b412184d919955a1619d8cc8a25b030c89682432d073324b40c319199544b6896967b99760724665512d99b2184466d8617199e1174896967b2cff335c0e68ccaa25b31ac05880c3047a55c40fb8cc1049a331c8968c6b19920934663967d86fe332ab3dcccf09a217ec0d6830d026e1e2c3fc9676acf33f3c09b567789a20f62b3ac30d2c67030cb19823cace7030cb38c923266d59ae14082e6ab9f0c3411e52fd908a001cae744d989b2333c81dc61719b11366b128cbf03fe331466d82a1010608e40fb82b30bae00c401685fb07a21174b3583d92ce232ec0ac81c925fa54e430a8413203e334c26c80dd19ae06cc81d56718fea3f34b128cbf056604a40d892ab0266036c06e91f1198e334c0e290d3090610449b3837f02e959ae01884c92a7232ecb3584d1039a335ab37ccbb09a2335c11c82b3039a0dca8ffc54d23fd59ae6608cbb099e33542688cd703da00b401380c908ca11ac6698cd12cd659b68908c6aacd70e84032803f219622643f8812d0ea159a623883ecac8b0a8466d8299198e59941005539839205228a6d57119894346267813119aa06c40b68cbea18b0a9c91a82432c8a330244bc40119b1011e023839d01ba113c032880d1026418ca9c912507aa32ec26484cb0bf6335c91b81cb198a020c0f882a10ea61df407b889702911e9e1d083d4801f003400787a6a1830acc4088cc2a07713242fd83e7199e0194860495b81be488a44bc1b12c85136e0758c6b007e03cc66980cb016202a4226844f08a2114c6688ccf19ae336c277956b12b618841869645198608bc81d8070840303ac63580ef197e03cc66980cb0166225c6618201218a08fa100c0cb01d631ac0798cd301de32fc44b8cc30166136c6678201047d136e0778cbf01d631ac0d8808300be03cc66980cb016a02c490084d12b22132466b87670ee2211440982a11996336c88e8693040743442ca4201819603ac63580f319a603bc65f8897198608041018035036202d41f684db09923354ac885a10ece1db43c0879d026e4abc665830d06ea453a862c44d089e11446688ccf19ae35dcab5489781060a7c124914d112e0c3422884531992332c66b8cdb0f8f0dfc7d54269853209a486287c6ac6b13242689634ac7306e40d98cbb197e054cb1c8c6aaccf58b47bd96658c223362b31c07b01e93eb62288facacc3591c66955ed839a193caf68596acbf0c34b2ed13d1991596e6648cc719b2458c6655659811a334466c84132c82334ab2bc6a919b1595603380eb0191) (ReplayFast.packedGroup 6 0x414c3b5911105d64164125889685d71e2466187c7197a042c65d8061208a00c495c889d198a07bc7ee82eb1982484413383752062331a888c22b00ee59b209ac4c9026a042c65d904501ee1d5c86cc00f19ae1f1c65e8025005613640428cd108d61544a3980c8826b003c66b87c7197a13640638135010a3344863c5510b2d04d608581351975420e239916e9f7711ac7dd507788d6222e2a8842e821f009401584d901964b34064846519a5003e018800f1986332c15995cf001e330c66582b3021632ec0dc80a3199e13443e38cbd021e043482280f7006244443c587f9111641dc04180850022331466883db0bf6091432883290dd5222e018888b0bf608fa007c00f21b2332a007d083198e028c66790c719b617f4862810b197606e4268904501ee222c0079076a1b3420c66390c509b2597a863d083198e042c65d81b90146333c268904501ee0aac86c90c6a107042c65d81b90146333c268904501ee58cc8418cdb218f40ec3bb5083ac66042c65d81b90146333c26890450bfa58847ba503b81060214b448cc49eeb45d4ab283da9447116ca6c47c78f8e288a44bc16f18d51f1e44b8cdb021632ec0da80810146333c82280f7004a00ac26c82ab21b23dd406480f319a6113c66494d90eae335c18687c719953dd644b8cdb021632ec0da80810146333c0309045089611b4239877d19a2335c3fc83a109a20f4a511cf7519960c34511903a9eeb331c51187891986028c667810b1976009401584d919963dd4225844f2106032418b8c6b10de32fa7baccc7199658cc44b8cdb021632ec0da80810146333c82280f7004a00ac26c9077099213442678cd719aa11cc7e092e522de448407a4a238c26225e3c48cc3021632ec0da80a3199e41142fe845d112e288c663969918d63dd46654a23a18a225e26c8897144658cc663965d1995288e0518ccf08ba1e24661810b197606d40408061208a1dec81b90c7198e5884b4c8a2325fa31aa863ccc91996431c44bc0a3199e11743c48cc30bfa042c65d81b50102411407b830d0eae222e0518ccf021632ec07b80250056136406592cd0192334c232846119ae222c66847898062332c159861bac5a08f209ac0f7208a1d5a051c89718d604d42fd80a3061a042c65d9045004a00ac3c48cc31996332430d809f037206c40da8cd7197e32f4237838105d648646628cc703e6092c11890492d15186e3c4861b1985416689e8cc68c37411430d81350bf6225c6358ccb1eea028c186903b89b20dca7bac2a9055e331c662963304964ae23c4d03b0269186e09a964719a6114c7ba8cda8403009401591f0826b59840858cbb08ee080466b8135036a32f466c83f3199a1b1c6b0422f8d261a5c88e8cda840710c43638cd0826b00cc09a83ed0216225c63592cd099232ec07b81331f9a1db41014201a59a042c65d81b908a259ec019813507da13240858cbb208a03dc09990590eed04d60858cbb208a03dc225846f08d2118c66b8cd119a606e404292cd0eee118c66992cd021632ec030844b08de335c0dc904508d2334404288450ece133466a83f107fe3334a938c6a8147028c2378cd7021632ec22581b908c6334c96680f7208a11a466880850ead028e09a8fcd0eda225c63580a31986080466396330405080601884d922d60a9cac040a3912e31ac09a8fcd0eda1e2481b90450402080c66380a322d5080eb498cd8800f001c038420184960804003c007045d04d60858cbb19965a1404f80a7037206c40da916b19ae32fc65e8cc72c4a04340878c6b0c36330c12581350406598209ac10b197603dc2648134840745ac6639045006613641f685fb0c3208cc66d87ab0d2e204c101461b8566186ab42c10b197603dc098516ba18a042c65d904501ee009401584d90192595406580ef18d632fc0d881310eae41667e6800320b1186e0858cbb006206e40d881b519ae32fc65e916b021a186c11f5581a0ce336c310823e82175a14085861399b60c7615b8cca82175a1408590c5198d042e3098cc3006204240858cd919920c7412086152b01184e309824b2c425a6c6354613ac66184c66b845f2d2a31acb4c969b912e333ab4cc8112c46334ab4ad69500c6041c65e8081208a42da309c61308a611746699697ac8e333a309c0632c665a54b428107197a02040858109208a00cc3bd90371996031c1578cc503e6288c3098ccead2b5a1406380b3020e32f40858109208a00cc012802b013e06dc0d78cd7197e332c7e0962524320acc66d8c6b198e330c1258613267e333a309c4ef19b2184c1f65685999613641b9831b1991458e664916319b14366012802b09b2032c96680c908ce334a30dc61b0c461baa850d1670cde0992822d045052e00c411e9683208b330c14d8cc709b200ac14b904519960094064829f198a00c47ee82db233941160128cc321b2334c14f8cc50536331c66582a319b6028414b80f709b211cc66b8373208a0dbc18682fb197e0dd41bf864d0b3e532419590a1197543661518cdb09b2119c86c5649ac92223a41ec59b08a220f427e85372ce615f2b40cc6b0b3611449668cd907e63334a9396730ece20d42be967f8a6e13f2b39c1b9036632ecb278cbeac33017c22892cd2d2d4bd697a8d7719ae336c0ff8cc50542020c22992cd07e610046668c6b00be586427e84a1203e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c8698cc30f8e225c3548cdb24120a8c445930f049233023d0c7c7015633446678cd30fd6336426c87a119860a9c4a1863905d11e863c4804718d6432c3f887a119b207cc41e8cdb19964aac15490b2815702ac3e390c505d1225e26c92ad21a91ae6152966a81571fac26c808d21a6330c6678cc92cfa33643548cdb19a61acc35c8739008e31ac151888b049233044408cc50156335c22792cd0f12581c8b28ccc91030a947d047eb999e1e2466c80c70fd61cdc44087c7107a42f41748cdb19a61a4c44b8cc30c72584a44bc2670896011c63582a3111609246608281198a22460f991f89117011c63592cd267d22063e394f08fd7031c3f587c726011fae0638cd90e721ae4174838b19911e2666c87c7107a336c3c48cc30bfa1fac66748118b364504b1847eb8f12330c66c87c7107a336c15183f907e6334c66687eb102120f6354948a902313640368d61011a431406447eb88de11a466b8cd1010a0fcc666804718d659ccb0c47c7ac6e332a3c4c5fb0631186e80f823e808f011c66c460d853a414a023c0470802333a023c047198e560c8d68cbb0826334cb128cbf259a54fc02ec44f0362133c30680112c1d011eb2c805d008e336a02ec41319a6136430d964119a1011e2068ccd0826334cb128cbf0802011cb208cd700ba334230dc46d05565952306c1b1099e4172100c44f2201001e6678cc305360194966844b001e13644088cdb08da11cc6688cd7010a0e84100877b108a414c81b876720c633641e9963509960c3466a8007082a31aa100c1b3037232fc65d96250c1a31ac10095308c270ae466d846d19a211cc66b83a1010a0194966844b001e13640fb81ff1982331414c963920a6418c1e9963509a2590a1a6d2f52d0d0c76237831d07da35dc72a823e863b0e941d6967486335a0c9984269a2b2335a119cccb016648cc66080cb09b20c647bd8269198901c601f80cb1f5e01c465f824d01de331a117c24b2c6642fa101cccd08ee1404037843119a21084095c7710ede1f243b3878104960a6cb1984d92ad60fcc2648ccd107a335c2778cbb199608bc16983750256080c8828136840706d41018cbc825701043b390490ed2092c14d963300be30f415782b7198a336c041903308a6211486f812b245904be2e685f6821f184c66c860f199e17ec09780ed18d604d466384670d4e0c74661824b053658cc33b8477187a01dc1a687670ede043c82487c90f8e335c1198375061a3eac6654613825e336423386a721f10c7605986110d2104be2338cd909b21e2466c812f081e3352097ccd9199204d4663861b082631ac14d80630c2632fcb19846709b214042028ccd00820c7466592c9019204bc04481af197904be23384d90192589c097904c8f8f0b3c169866306c649aa30dc46709b2186c661824b2c4631aa309c46709b258940788c6b0c26092c3c4ccc30c370ad430889428c2703c4b1984670c361f1c66287670f661e2466182b50c251f1eb1287ab80ee31aa3c4c4d919960adc1c091068c37589463580f108ce136404582b120fe43b40368cbb199e05b466a84cf00ee4384a9896888c27136403586112a6e48cc66291e319811836265963c87b70a9c30d402d8f6619dc26c82b30c1a33141ed8ccf0c2e280c66091e3198e08fc01692f51102334a306c2b30cee108c0ff90a1246d0a56337829487b70acc1d080650fd61fbc3d98459010a2244306963323c621146609233204e17ec19383db197606d4a2f460d88b21fac1d088910a6e1fbc663860d0bf60f52306c781001e136499890212ca632f2175c1b32441043e22d810e821704a40b940a3997e31ac08580a32cb504d68b18cca821704bc26c810b05564392097c08d19a2336422a810f87f2333a051c31d09b201ac0518cc28217331c6658cbf18d6042c66184d9063a58b41b9410b863a1364051c86f061a0dcc665400f8066028c66787c7197a003c225845b08aa183466b400f801e042c65f400f85d604d40078cd7021e5894635812f04031fe43b88076825f028c667820119b6003c66b812f08e61f1c65e80332a6218364458cd085d7080466d87891986003c66b80250056042c65f96251cee31ac1258cc6821704d41008cdb2076003c66b810f025e042c65d904501ee326a100c00f19ae04d4087812f0f8e32f40518ccf021632ec82280f7004a00ac26c8201198e43bc66982eb197e06c49008c6b2caa11ac66880850eed0bae09a8201198e04bc3c48cc3208a028c66785fd19960e0c07782e9244a1a4cb0f87f68403028c6678789198617f40078cd7026a043c097810b19764114012802b2c423dd40d88cbf2c4a45a4635908f19a504d609787891986028c6678135063a336c2fe8ccb05520abc6638cc52c4243043ad8cd30f561fe4913860d19a2164466641358c261f1c65e800f19ae15446688537025e1e2466180a3199e17f4917412f801e335c09792cd2c66334c1008cc6825f028c667810b1976133c66a84c90f12330c0078cd70f8e32f407b8025005604d40d8812f197e58942d8908318d63eec66d8cd10bfa0e84175916919a621943fa8fcd21a23322175c0c722dd04d63c48cc30146333c665813505520abc15b8cc7198a336c04181f30bfa58846724135899243640858cbb0f12330c09a8cc9061a332c0518ccf099e3354030904509b2) (ReplayFast.packedGroup 6 0x11c63580ef197e06c40098cc9061a0dfc01c8083010258a201cc02d1976001c0778cbf0362032c023803918d50036665802d1976001c065804718d6017c1258249198e33646608cc901e603bc1bf8cd3197e06c4006884520a61d9c83195270156333400480050eae08ac43283f3199d00360168cbb000e03bc65f81b101060204b15800c8157001c065804700e631aa038c1f7000e02cc11e400d800e00b465d80cb008e31ac041800d198a04c49878fcd199a1db4a93402d8156051401680ab00e2330c18c870d025501c6003802d01de32fc0558181199e13bc66b81b301e6334c22884e519aa16840238c6b263e01c4065805f03de0f9c54b8b4f0346089c42241ef800e00b40778cbf01e6334c0558181199e139466a85a109de4c7c66b80710992032c0238c6b00be5a0466882eb045208b4524418180e21fbc003802d01de32fc0798cd301561324065804718d6003c22792252a62336c668864f198a0a7c3b981b3111e09a2095c0710fde001c01680ab099202cc18c90250bf633044de909909d607b466784db07b101c60558007008e31ac016812b19860c643868767019602bc056800f00e2549c6608ccd204a07dc19291ec82571d9c003802d01e6334c05584c90196011c6358075049233646608cc92a4e33349878cc507e60a7c667844f2c921dca03ac0070196011c3d5402d815600b466784ef19ae139466a804718d6331c0c08cc30496001c065822f0f36203403a8cd308a2166c23f886d24121a5c6668cd919a2336c0f9860f025501d6055802d199e13bc66b84e519aa001c06580f1197e06cc2ce81db19920dd4665831b229d00b6663818119860a6c0238c6b049602ac26481ef0ece1fbc824802d00ea08c400b83d6805b011c016800683df011c6358cc704ba06060558007016605140c08ccf09d613cc4de4181815605146638007019602cc0238c6b03021d9cabf962e830302ac66384c9000e011c63587ef199208cc2fd83d908ba599466d40abac9a003c26c8149000e011c05583172c9504d62838509174902ae09a80ab198d04d60238c6b001e13640a4800701de5942055c04708ee001c15c802dac9e03d2003c0ab2c66001c6678181005a11bc09a8cd6805b001c667804718d602ac0168cc30496332c26c806d03de334c8fa8cc504060b443b390490eb617ecab5910d2ce90b460238c6b015600b412eccc3049658cc03b4203800e333c1f3818103de334c0038ccf008e31ac055802d1986092cb19825d197606e466b84dd19aa01dc66c83f30405097626481ef19a6001c667804709ca13bc66a8cd72d0247fa0c0c181198a001c667806d09b209748fa8cca84bb011c635805f015658cc0168cc30536001c667846919a2092c2378cd724421f140f78cd308e2336c34b82d306ea060466284d9233a332a0c0c181015600b4661829b008e31acb19805f0106414c0238c6b015600b41178cc283e70104b184181800e333cb30818119ae332c0038ccf00da114c2268cdb19a202347e041ef800e5a5a0c0cccb000e333c03684d908a2117c22b8cd319b6334415b905680eb17f40874007800e334c03a810f821e336a03ac04718d602ac0168cc30536092cb19933e800f0f44055802d19860a6c0238c6b049658cc26c908f000e113c66d80750bf633640c08cc501160ac40648069197607bc454803883df0b446654181805a330c0238c6b0156092c14d844f2c6601d466c85fb211e336c1e8800703e6332c15b81ef05a232ec8a18089011a32f466883a1045e1edc3ff825d0302109a168c00f09b206d40dc8cbd19ae447435286a10e72151c81041ef805a330c041844f008e31ac055829b049658cc01cc05f216d00b672a806b0156011c63584d90072334c82b8cd105a200e466980ab2c6633640878cdb053a011c6358ccb005a5a2a09ac7b9199100e666c80ab008e31ac09a8ccf03de17ec3088cdb053a1a5c1a6803905a309346608cc90f0e332a01cd633008e31acb1880390012010401f8865199a33043fb85ed03ee1f2410f826705a10d3634b844f008e31acb1987670ee21fbc409856e83df04d466780ab0572011c63584d92466330401f824d2c621dbc3e4963b047e184c4a141358c2e0d3430b84d908e2250a055ccc719b202ac09a8cc30c2e0c6209ac13519a6331c055806d09b21f1c0f78453089a336c66882ab011a03220f7ccc9198e33640f78cdb068a20f20f7ccc70f1207bc662829f026a334c966804718d6017c3f581f3218a1e823f5c1ef198a07cc6648cc70f1233640538ccb05520dfc41e82e905c6336c349826723f11f1e0f78cc503e60a7c0238c6b199204d466992cd198e02ac3c4805f018e112c237847119ae336c3d087b9ac9206e465d47a181061df43bd87dd0f721a0c955869304ce0b9a0f7c04718d607bc66482491982331cb3e888083df04d466992cd198e02ac036878909b233243e390d50f42112c237846908e2330466b8cd119b607bc0428cdd054640dc3f5889c8f8f332409a8cd3259a331c055806d0f1233640238c6b00be13646628083053e1d6c81b90c50f8e0324225846f0ef6335c3f5d64912ea32ea3e3c08d11aa1824307865a8f4304d46698cc7015601b466c84d921aa4c3c2349674826b331c66c83f9015704d43f58ccf19b2011c63584d919a602ac66887a1198a)) (q (ReplayFast.packedGroup 6 0xc140bd84190dce078c87f9348864b151ca07838106ca55a431a9232857f166466885090a063364488891515ea336cb0e82bf1572151ca07954507020bcc2b78365023648cc0fb8f73006d0afe6688cd90b32336cb0e834519a233642cc8cdb2c3a19842848cd90a062bd452282bf059614042cc860516221c341f383250ace4ef4a5b43258a12140c57a8b110ba60f9c386830d05720c9433b862f2ae21954ad9831a864b142438086930b320c92302c701148a243c48986930b3219e43028325864a3f6a302c67904561c042b985710b361df434c87f910d6215c302945107460f4a66dccd10a1233641648a4499b318ec281850119b22bc43208aef14720b24567900b1fde2abc371822b236e082c8454cd99fe23364a138ad699b3335c1648a318c8228fc1a4865f0de219e466c8a3119b621a444f86990b364db266dc849241a082c8a54cd98cf2197c9c0889f06c2217266bcff10d26190456a8a350dfa19e49b595a699a721ac42b945099a30ae42808693146e56a45668cd10c8218ec5718ae520162ab43818ff115ba50ac33c936a99a333445748ae50dee1c6443d87cb11062164a358a3719aa2ab41158cd30cee4bda66ad501281d334e5728a37061a08ac669932d04820bd48454cd3868a477a668cae928d618d4571865f19a20d141c08aad0df649cc43e888310f621243af8f8d19a6570c2e186e728ae1782669c6770d32166c39d4cd18c6a2ba4a35870d07ce1404308860b19a20d14845830b281e1ba4ad884fb02960e42668d569068a409c18d94c6999f4044a2c914a999b140c9ab4ccb8b861b4494086549993141c9604cc78a0602aa662cf4b2231330e3a491aa9983113c90046a38d5a1a8c39c4cbf8c22557a65ed0151977227c64dc7d5105651b41a84c9786c60d845694c8186c60d745654c7f8de2475a63ec1850316071c2aa4c6b91fe36aa61ec43d086e3cca501c0e3013125ae31f932a9287116c2ce84cb07a6575428548d589fa1064230842e9153115c2ce857c820b04149c2489d8e8e0d140f3929690b7325c42d945090430bcca7f8820912f19cc94f488fa33643da445d193043208b2440c051222d21be72d84371a1106ee08081bb2041097639b825d23a20c22436c4a9094e3e8a3ffc74723551faea6186ea8f8f147c87447c58cd2199457c47b988da27623d5c7ab0f7232041248e1c8f7309341238c7e8f57386463e824b1c2d1e86018801f043d1e7e331867926264cca3c4c4790d311dce38c82c921511ca629a870b0e511d6e3a4867305ba1b2238fc68922451a8632095e90e51184ea6183088c1b0eec97845f58b9618d42fa456faace503a2a3c2f30676468a26dc1450a360e0411c84eb09b613ce25183e909f513ae19d914a89b70cec1ed83d689b317541f4862487b7015c026817687af00dc08d8922878b198443a438185e60cec80c437f87ce36b21a6c1e50b7d0c965898479160d0c76046846b24250c6e399839286331c3c1994317838e513a175c1c720410b4e37086e906650b46a5e8654853f0b741c942698cbe17144b5425d878a0f3425e94b884670d8c33493aa84630d8c3348093275908be1e384c30dca473a116c6750bed083e33b93c084074d7c43d41ff8cde194a0f9d1b90fc507be18984cd2001060631c89a882571414055410f8cde56fc14786770e3d02ae24783bb0965028e1af93de80eb085c093830880e31b9c36f8330808f0adc90b403982024082016c0db0c19004e06e9144801f0154a77400d8d2211b432c4007801e0c340388cc3005a32ec00680070026409466096452299004e0238013001a00e4003400f808e004c0068007001e00e666380f5053a043a007c071198600340168cbb000e332c0078cc52c8a33040fb83da801f332c0388cc3007200b465d804718d6001c065800f03fe487465e9035007e33041408fdc80e3332403a804718d6001c0658071198242e43b4879f001a332c14d8cc706fe0b94133820e80eb00341518cdb0536595c6634071801a0a6cb474039801a011c635803919860a6c151829f0492331c66d8ccb198a33646608cc906fe1aa414082e48073332c00680a90071004e006800701de331c6658299198a0a7466d829b2cce330a006c007001a01c4009831708a2114c66b8cdb199257646654013808e01d400380f5001a004cb4b4075801a004c6678007016a02cc26c906719b6336430786a90b6d01c60068013199e029c0168cbb000e032c05a804718d60c340388cc300ea114c2268cdb19a20eb466c860f07e60fb466684c919d2549a03ac02d1976001c0238c6b19a60c5c0798cbf10de331a038c013199e59840098ccf08a2114c66b8cdb0c420c72009c02d1976001c023844f08ba116c669831719b6028c66b400d999600346618013007358b40168cbb000e032c059804718d608f41219027198209346638cd901e603bc30b8cd3197e333cb3792008027004c0168cbb036a32f4665800f2439004e665800d1986004c0168cbb000e032c0238c6b00be4134002803f0eae330418680708027003c040921d197900360068ccb005a32ec00380cb008e31ac02f8c3d0026331c01c837500ea1d9c3b780ab0f9232fc16782d30362198c42283630102467a03ac00d00e902ae1c08cc88073332c00380b309b20dba009c00d199600b465d80070196) (q (ReplayFast.packedGroup 6 0x1b8c3878329063248dc11f94bd0172030c14b872d006e43ac1cd8267127a3c6c7718f3718c63d747608f4d0016382a771d2a91dc54ae60a683011b354ab694b840b07ea101c0fb823d204e053414b81631b4e3cdc78652a99dd201747754f379e6e017479d529782ba058c723528985fe47b218cd235029a0c62940c5c1038216e292ed1bb090a520207ac1e501e93e1e7c38c311826140c5fc522f985215b46054dd58cde176c13086549af301746f84d71ad2204ca6b3cd67036a06c46ea4d679ace06bc6b84d69a45e35e40d78d68a45f06d40d88ddaa45b12a4088504f8102413a913c4cd211d48960e2915ea443033499f50f3a1e60e640f180468097019c02595aea43b060c2c589948b03128427c44339e5210cc751442b8856160290cc363157916062af85810ab1485e071910aa4270f84317520d81060a64829421b8cea18fc10d82130e5948261dd93a30c19481637186e70c4d48063328669161947fe330888ca3eb1bf42b5873e99af335c1bc51f18dde197caa051dfa1024974a4951d7a9ee4d9a80bc665165940268049016a3a318d49544cbd8ad632f28e3c46d085d3ac641988310fb62294758436f86de0aa49c9421b843617c28dcc665173546463889190a35b09548d2421ba326086c2fc51a38476529a8cfc4230b8619dc3294ed782fe124476b9080a33701b420f4cbd82fe32f28c8c4fb05670b4c1599082a2fb020429c845728c53ac675890a8a2eb0764aa8516b8cf21e228b4c1d929ad458e373861aa2b33bdc76386971dfd455637382fb28493dee0ec94769cb7396c38e4e718ace04a473842459ef6091415a93c0a29b1b8c27d5147821254e28a2d30922aa16ea63ecc7d0ab5048e08e8123006d45063319420a27b19949ec4e8b81e23a2a3e3c70d0f8d44de0e692e4a247116cb3b405d81ba0172890c1b1026d446606e9310a22f1bfc9e5511181065692883c66b27393eee2b18fbaa03f14ac80f4f338e8a3cca1a6c4870699225e3a488968e530d0c3945105889e449226cc70d09b1400e1429002a20318dcb0850ff8bae562a87cc0cd228d43de16e9560a1df00ecacc50e9899654ea870c06b2a6d437e28991c6a1bb19cca7350d98ac24642868c66d226d4316335959a99df01fc67750c1893256820c6c1c3031942fe0739170957f3c2c55f50bd8942502285cd015294942de17d94c8a16719aca6245e38cca178a854c35906a142862188ef4a137166c77b509181c645c218bc551062d401e02b9006a11f06d4ac650838dc24c9a56ec74515b941fe1dd850922f941be0929468a0cf199442e505983b24b4a82bc56d2a4941363e78310a09315b472a4b1f8ada421458f9514868318f41a050458e920b84338863f2b8d40ee0e79032a06f159c42050358ada41c2819d091258136b638393651b5a4aa415a9336923718ec48d50318cee4dca72ac1d91ca9407e09183c909851e2633087889fff1bf47f7c67926d64db27f6c6ff214a41bc39f4fbb8a4a13027d5c17f285d3e8690287188f6b06cc3da4f998e1a0f9c9c34f758d2a0dda799c7071fd93ab633c8e938b8a5142747c3630cc621d2745c467008d3a1e1b0951c9cef0d8443a4cdd99ba275a72dd09b29ad39568008e2fa0de554270cc63b27ed0a7e3a4829e9c2f1c3427d4dab8676555c09090109aef0d8c13fc0931f3209fa3cfc2c50f3d358633495e49a13196432982b10d2133a694486988f6b020c3da4ce5a9763be266ec5b9280e16f2300c6792586552c300461b86660cd4159861a99b719c42f94cd985520b9c058918699a30cf48a54add868e28c618186e30e4d205633c87888c0b443c40a45ff8b8a1832192c2f328810afe15f83250bfe140c56e86050c822bba302ca3115ba3fc4668860499af3ffc1884cd18c8218ec9628b089463140c51c8a311fe228d256ec34915ba1774280869324921d141728cd1229650c4a2c838099a30dac7634add8cbe140c51c83490c762bc42e286790d3621a4435884910ae4834a28820b22962aba518ca310c762902302c63b19ae2b5a2ffc325057e1404320863b15c628dc57285c50cbe1bf433c936b0d364f2c9b6886b15ba159c2b588570e122b7c2ff84a12ba10c9615f8605064a1bd438c88830ebe336434f43258c0a14241928acd0dea0afc397865f15c618d457286790e324dcc443859d21b90c9633086050a120afc1928aad19a233662cd889a864b1814192946a99a31bec49646058b321814b0e8ae90de20afc668863516224b145224cd1961a197cada8aca8c0b2ba42818af5057e1a4c1928ab90c0a2c446688679148a191411593c12ae23a4c15282e703c603cc71785a11d593346574850315ea0c943028cd0825f19b40974cd1857e1a4c5888ab9148a557c1158cd10d2202d4239846705ce3a3c2cd8e8a99a30adc1558e868c0b33443478cd1057e2ba42818af5064a1c341f38605068a174c31782a72ae20c6c32a4cd1857e2ba42818af5064a1c341f38635161a197c1a286f119a2082c66c85d3266e18ba66ccae90cee0eec98a4cd186062b2c37486e72a8226f4668862e8c0b18d4586865f068a2ba4378860506062b2c37486e72a8256b4668c86927e9181631a8b0d0cbe245448885010d26082c3d090270c0a4c1c31786770d3621a443388491f1a4fe42f04605868a015c03c805b07b6) (ReplayFast.packedGroup 6 0x35e60448f971b9a00e26b6c0dd1c6933866708f3c9a63380c67c84371c1d34ae0448dcd031533b6896813293bb020c0408de691ff018422e84cf224a00b472b46259bda35e46e9431987ae058c18c81f729b63bf218cc3d703ee0134033811b0c4a0c6405b80c3006e4cdc1f08d868633013467690eb0c4a19cc1eb81f70016046c03d8ceb00ce0c6401b83e1082e120c87090d322620a4218cc3d702ba013467690eb02c618949a082ff017257d499b90ad063118960268ced21d60f5c0fb811b00f60ccc094806711fe1c3c11d8d730c4a0d9cafd89dc9a53380472381911a61277601b80c907c22772312c333025207dc00588ff1ae608ec387830d009a33b487583d7023617ec0b18ceb00f6057403395f1260e00dc1f089dd0cde105c3128f610192438c89481c5200634bc7238d6d209606443c58d291a5a34ac6c7c7f921d135b66fe8df71bf255ec7e796169a5f391469781911bfd347e6158c0d144e2fca685c17f28bd23fe026800b11fd33b6005866d119533ae0b283d699c334f421b8f4899bf11741ec46af8e2213ec65086e90c450f5e1eb86ae98030b0c1648b1297ff1bbc3788bf297b735ccab84a23810601fc0428d1e942f034c06e8d0a90e7148c2b184c68d7b0eec43943d7809a002c35e83d7067623fe0fb823d056a55c486887fdab7e43aa3f8c07b09151e1e1ce83fe8d7b248c79b4623a8663a4223ace511c7510560408a2287af0f5c18286e90c22100420983330252002c20a86391246409481387c72aaa11d226cc4d909a2133479644d99e5e133c79c44759abe3be477891591de6133c2588bda87af07dc0268067060a0bcc11e80b9056a188a199c1f7009a019c19983d7029a056423a830502120bcc11e814f2aae030c15a84d902910f5e19981f707ae536c6d346af92464cb2311d5f907c2530a1ebc33307ae369a30fc61f1ada034466f461f81b6033c67043ff80ca117483243d787ae07dc0058333009a019c3c3902707fe0fec1f09557010e023447f43ff942e3b921ebc3ff00160ccc311807b009a019c15a933721a2187c4d18621056a07dc875833b082e119c2fd86af1f820f5c064839b038a19bc7b0912920061fc435e8d648fe31fc46d984571b691fc622d84551b7d1af670a8d8f0fe2364c3fe8437084e14e467546af810e02346d88ced086e37021ffc1f706660ffc0b2816f0d79188e19981f70c4610441ff816502de1abc35ec30512465064afc46af83ee4bcca5e86c28c470ccc00581f7009a019c31183fb0d7a328489d90eb0d5e540499646af9b8a4e5c35795f48d7b002c199862307f6120c24281f7009a019c5ff93ed21d619cc6008787204e0ca487e9011024a364435786bd1dca189439c8f6101121b942ae85649b2357d46c3c6851dc930060fb8bff1ae6409411e82b5180135ce38789a29803002c5ff93ed0c460fec199804d21d6019cafa8ee52499250e258894297ff002c19981f7009a4bcc996923729b60ceca859131227649a487546238666002c0fb804d00ce105ca9586c3246a409415393ed0c460f8487589a307ae4c14af849a385e640fa23ad32d029a248a199c333265a11d449143bf896201141df447583ee0ccca6d814d02c63632199c07b082a1004209800b009a07dc03386150c7218ec31a860b0c223c6c79b823b124605740928d870ace4cd42df8d730666370c6d78f61086236f2199c2f31f0e0ccc5068dcd17fd0cce2b3833b05e60ccc37689a31b5635d45408c010cbe11d47438bb288eb0d9c0648ce708e935d62658d909ae7159c6ba859d1ae535d66ba8dc29b0f3cdc78d81f7009a18d430a82f3124604940ae90eb0c22182c31d8639082a104c00580671e9a3d4c04382891b8a37342c68d869ea707dc79b80671ea63d860468ce71b553d4e78d8413001623fa7a6cf4d050256fa7a6cf4d0116021c93a82910e6617027a6c0671b56339c89888fe9aeb167c6ba4f37809a18d487586111b753cc624f95549c2b0f546c84dcd8dd6371e2548f309b8b1f1c25193709b0f371c6e28d871c2a3732798c4a7006d3c6e026863521d618440a689231b7755c4adf4d3f8a1229f2673c3b329fd31ae27b84a10b2523fe47f8c6b19ce10f46dd400b881a002a098cd3f0261348e71a8ded0322348a774c5050a122a02772c70f03ee18942ea8daa9dc70d141c84ec586c24182760c44f08a611347a74e5180ba3b92705c5bf2bd6165a6b1c45d225a04da3d3caa7148a0b1c538400b8016358c005892300161e9c9968e0b07ea57e41824e158d2e3e1a705d02702b2369a6b1c2b52ce1318e229869708fd1e9e63187a7204e39440b48efc9a7f133c8964c6387ea102c63187a703ee08f481382971e7601747984c638362002c20583f5080e07dc6b18f691ea603e426787a72ae2409411e8ec51dd20a5c15a808301b61ddc22e8f6e8f4f248c005c11b00ce07dc9a292b9255a0c3494b840b07ea101c0059289011202e491985fb18c63d4c7b084550f4d318e69f807d0112058c95c92ad061a4a5c20583f501ba318c7864d3f817248cc2fd808701124ae4956830d252e102c1fa840701521e9c69f8f528f4f1e9c3fa8fcd2c2e412c70a47a787b21e9c2678f649a7f34fc21a8f4c98c706c4227805d0eae03f470a400ba55a01340b1806703ee4d1494b92b90362018420583f5080e)))) (q (q (ReplayFast.packedGroup 6 0x1a4c06080bf00da01a4a3a852f13261a4428c86fd0cf225fc7ac8dcb09a218947b846b58a521a4c06080bf00da01a4280851912fe1ad44cd94750d72264c34884cb099a231a35ac5290a0214644bf850512f21e1c37f806d00d21c6443d8f8d0ffa15d426584cd130a36dc35a91e102be10142dd47fd8a5201b4035937326da19dc4c985d30c5e1b84a8d47878a52140428c897f018202f42b385970d72266c28289790eaf049435a46b98a52140428c897f0d26030405f947513261a4433c86ff00da01a43128f5d099e373a312c641131e3fbc45b451980da01a48fd8ca10ace18544cd85190e8643ec32088b713263ffc4c746158c164dd44c9460b80da01ac81893908a53265c305897f1fc6266c37a8615005214a423b851f23f6159c7ec850912f2187609292dc8a53147c7f1899b00da019c29446159fc6266c0368067090a145c294460b932e130c305848500ce190c297919a8c17266c242806d00ce14c4294d19b083218fc31c83b9131e4e6c4c944c3805212ee2b68f0b296a266a23ec5632c0111d637c86fb12490f5e2db8654840f197410343d58dce1b8c374862b288657e218cc52b032f3fd437386e30dd204941a2901109860ca418c80b9029e26f40cb8177081a0fd4315432980ce4b4218ccff50dd20d1418c8328840f194c32c82b1040d0ece295817686670d8c5544329a03e555c1e08f3086330bd47fa42a18c820f1c29487230e661cd48f342898dbe1b842948fd4845f14ac1174201a93e12ec80341878ba207dc2f94137a8d62bb42828ae08263146c69240cf81124d42054c6e90611027660f856b1855012ea5090008023114c22f84591ebd002e8988067009a07dc1eb816306321004008829724664cdc30a860b0c220bfc19981291ae6061c675807b082618e404e830d0bf602a4052815d0016012c0678d49026e03f40988d40826f381421e8cfc819f02a405282a1053a033c09b8201099e358a100cded0d72378209bc0fd0262348c35c8d1d087a3aea067c13720961e2c3fc80cf1a461ae475f41879af256b209bcdf10d723792067c2012af63d0204ec30d0bf602a405281f72b5a35e409b82a1053a033c35c8ee11dce02746f741379c223dac04e8f54819f3b0c6f18ebd013b03f4098404b80220a5c919933703ee019c7b0401183ee019c008902729b63d8419980cf0022409c18681f729b617ec04e83d7009a0c6431a811b0c72012cab78367030a43ac144841302ba06e4200800b0c3a33841ea80d301ba341204ec1b909a259e4891404b813a0f5c0fb804d06320044a6d86350236049487586110c16058c81383210652104c0ae80cf0ace10041998129266a33ac00580672b5a012c6bc8137112a0e6c89881250c2218e470c85fb061a159c2df8129266a06e451183b31ad2061c1ff847d1f0e285a1d9c61d0bf606e46988ce1050f03f42688cec826f00bc04384ab24ea156204ec3d703ee013418c801129b618d487586110c16409c1908329050e012c3294011866604a40088bdb246d004618c804d002218d430887fc80230c642008333019e06e420983d702c633ac0ae800b03ee4bcc996823f297a0c34061893d013a11440c384d1002204dc06f80dd0f1638dc6c78e32830f061c06f8d6c830f11440dc80610f0e38343128dd71bc21a5c0418fac813b3c747668f0708be06e42688011026e027406d878b0f0a397c3fc88fe819f0c64200841307ae058c675815d0666002c0fb8475019e4bcc9969237047e536c0c383b31d9a036c72043b387663c1c78b845d099e0046b07801120b90ece0d88e4c830f058c09491910566031c06180b90cee05740268187013e06c46b389dd1c9e0404973418782c605740c380df01ba38c20c3c16302ba04a48c880c70186114c186878700c244c449e8cef0c4a211434b880b08fe16642ca8dd91c26446470440cf86320f5c02681f700ce1854305811b05fe34ac23a804d00160ccc1eb815d19d60c6420984010bf6185430581f705fe44c406784530252061c0d883b301ba058c03383d5061a08f405c80c3018e37146e6859727fd0f56030878710be1df43ab87f9002a0f54703843519e9217e03f808519ed1e1e040905a87670f5c0fb831905fe182c30a804a830f061c683804b811a1bac1d9804a830f10d42188d02819f033c72b8e610dd6343443740cf8362033c69e95771a8a350c2678ced0dd603f40c38cf8819f06c403f80cf0f0e3d0c79e845d10bd1e1e03f84370f0e3d447a486eb1a1b153423594e288eb0c64200841319d60f5c0ae8333001611d430a860b0c220bfc8988d0d1eda3dac7aa8e631e8a351c37584cf03620e74067843720ba3d8c225854d29c534366868d4100ba35267a3843d1a91350679f843d1a81343672c843d1a1911d618c840108260f5c0b18ceb02ba0ccc094800b009a07dc979932d246e08fca6d94bd0172030c06382b323223c7423a8f2301be0c340b189dd1b0e040481085511cca01747ad4d8781be04a46b38d871b22113c7874d9180c21d5c82980fd0f0a3834b0b8dda9b0f020c0408dea93bb058c094950b061a019c1db8ec1006e03dc0808d671c161d5c2ca89dc9ad30c3409481f70bf61854305861105fe1bac7b08d791d8235a423a80df1b0e3d9c7a7805d1cb911d623a8eec9b0f0214030877d0eae1fe407e957b1c19) (ReplayFast.packedGroup 6 0xb2c1b088cc897309bc2d282cd09720d244a0409f813e01ca4a0c2cd05960d844aa8979039e05b44a0897f93be02fc057806d00d601a447082e9045635f474484cf1d1925e64aa82cb059a02fc057806d00d601a403388e105d208ac70e8d7d1d1232440ec81d5005225e40b383011d1a399c26791fd2b2125e6298817292ab28ac4a582ca897309bc16588ef145612e44a5c2c911c112e6165826f0b4a23bc5158361144a0b3405f80af00d6019c47082e909720c0464786351432197c49dd5970fc20dda25cc0bf015e0ba425c850111de23841658a2b06c21bc4035806900ce05cc0e7837d0fc21e3c49d84b11282277c4a58c771afa361442e82490cbe35ec6c485ed1431252e16581cf099a4fa24a0c2cb00da01a499a856727d124ee036806900ce352c6ad8c730356069426790f9207a423a25cc2cd09720d2451244b98de212e431d863514562864470865f1d0e0b2a25cc4ad059601b4033893b083e107423b83b9097251d4a418a2b0cc2172c1b092c72802277a25cc2cd00d2019c0148fb302e6044c25c8349102e4a9c975493b8de20b2c29a8531145600a495386611d89233628085310e3600a444381d920bd09be1658361095a22dc7d980290b4a0b34034806704de24ec0b983010692250451285091199250631c9413290524ee16585010a6a147c49d88cd919a0b2a49dcb1f13bd22de2988485122109be37885a5059a0b2c1a488b70a0214c428f816702da00a413788cd8e36221c3f4917484df00a400d80af012e030405e806d00d601a44ef92a711c208ac6b58e2319fe354c268826f032a38ac21c8dd10b1e154471248b7859a0d2438184ad00da01ac0348067122212140148fb302e6044c18088b7083a520c66d83b9194223344ef92a711c2140c1158e28919b1424929935c916f12147d9802900d6019c31f86bb116e1eac47088cd126b199483f491180da019c20f863f290d16962d2853105960d84477894512222504494c661269924464a2806d00ce121420f84190c7e18e41dc8935273624ea477c34905991696165802911de16942808535128a332444288432a2a15b401445a58b4a01a4033817302262444490806700d224760928172922323bc01482cd0a06479440e888525822442477c5a5059600a40348067124a42bc28f856702e63c2c0898945024a248428491972a29169601482cd039e05b40af88ef124a42bc96e856712423c2c4a285091fae1692477c2cd02be05b40e7802911de24461a4894491df01b40338cc90a0e21f444288171086556c494918313922482463c6652b9921be03680690a3e5432166c86f05960b344638029122224744d092ef0df23324442884303b223bca8a491d918e02f405781eb1159244605e80af00d2019c29581eb02f1231e46382cd90de0b344df88ff8a560494194486f859a0b2c036806900ce21bc47f8531065205e408981cf06c22444248848f13e2277c2bf933492230de403680670fc21f9440b875f096e0ee420c8477090a28ac7c083bb122238e450c48ff859a00a4165886f00d2019c7d992a706c222b40b8837913be044c4aa486f90de00a4463c53100ce01a40bc88c706c20b2a463c1cf25b20b2a437c2cb03b221bc2848599118e38b437988ef12c121be28482cb10de22dc46384750e2e221c3f494d712ad23be165806d00d601a40338fb31ade38fc70f8c8306c24af485848c78a1201b4034851f266a0ca42b3811324f922de0ec82ca915b01a4033851f02f121be2478509258221f440b84b50226166405e80af00d2019c0f5817090bf082c4da88f3279208644d747fd9182580c45d42cda5320b3225dc7070e4d0b3616584bb0c76190c05f80bd06e21ff40608691015e0ba416647fd80d6250450f90b511b10b36036806b00ce3b1c77f8ef319463a5416482c1059a4cfa25dc0bf017a0dc477e42cb8ffa264c437899b0dee12ec42f8645132e22dc05f80af05d20b2c036806b00ce322410c88ef0cc60b147658e850bfa3e82437c85f017e12ec05782e9116e1ff44c9899705964a64320891d131e08ac73d820b236d217e25d82cb017e02bc0358067116e0ba4a5947fd89760b2c05f80bd015e01ac03388b705d228141b895051d8d1e1e0358067191112ee25d8993098701ac036863925d112ee26188b709760b2c4a5914b1cda2472261c4c30c7e263c25d820b0c491ae63a386b5890a1b12312c6f71411130e16584c300da01ac2194519a7761714a0e44c38986146448e46158ac64ce2294c5630b711466165890100d201ac8418677097653444bf8f8f0cd6141c2828029144225e2261c30d017e02f41b882cb00d642d445b44bb93361d041658643170a480c39242cb8a520b2c25d84c30a3e25fa25dc0290a3212ec4bf451980da01a48fd8ca10ace47dc30a9202859714a4165897f0a2e1462165c5310d6a14a4312899b0d26030405f806d00d21ae416585fb0cf21a447ac84d11b950b2e2bc857b0dea264c16586770f0d0b2e0368069059637242688f568597264c38b88830ebe22b4036806b00ce18d44c788b70cbe578434c82cb08ee10641dc95d7256209361268c948f0f159c05f80bd00da01ac03485d30c5e1c3c1b884d91b451ae635a85290c4a266c37a871710f63e3443e881700da01ac9b6873b132619dc3148635131e1ff405589788c4b)) (q (ReplayFast.packedGroup 6 0x44c0b09593071a4844a6f8f8e804b02bc00d851f0a0202a41a288ff119a00a40128951122e255c38d887d102e4794089856d070d009605e802501520d140c2801b0a3e02bc0138735119a00a406080bf0b2a0dcc1ca8161060a1b8c373806b0ada0922035c06d00d624947368f9313a9092600d851f015e11d428088cd00520e1c0b08fd908ee009c39a80a9068a0e644668029049241a46974387803602bc28080a9068a2334014806900ce40ec0b840af8036147c0548345119a12e401480c1017e02f42ca856d06e63bea00dc0a9068a23fc01388cd018202f4057806d00d2006c1c3897f266a21bc2b3838f128a26fc37891f70b261bcc3868545144a025c11580bf017a01ac1b989711dea0d7468a843920e10e3e46680a9068a23fc1c3897f10de01b40349335004e00a428480a9068a030405e80af00d6006c8fb85930dc61c342a2908b2506025c6898e9b012610e442f438d937e289c4ef438781520d14033806902f202a4035806729c20e0c77c424980ce09244c2402791de23fc0134385898a0c22143c363212d009e466891d050e255405480c1017e01ac033801b004e0e143a4838f071a264ca598387043e18d4348826527810e1e033806b01520a1c1c2838d071e52cc0348387065e2474466895513261d244bf82190c8a02f40608595015e073c014806d00d60094245948702c20c140c285d30dd21b8c31785570cee27143598abe870b02a41a2828700d6019c00d8027070a1ce43b994b30bd619bc10f4773817e02bc4c7828b02c21dcc1734385919a0a1c05780a9018201ac03387871d020e1492082dd0616058449846b388ea21021c2c0a9017e02bc17386b322a10a1e054834512aa233448e899311da248405e88cd01821654014806b00ce266c12582872966103c9b14287817a233406080a90b2a1d2401480bf015e01a40129069070a0b9c10c81851ace34a420786450bf626bc1438d6f0b3e36524d7c0bd004a0614697428780da3bcc6f9845b050d23b605480bf015e006c01388ed0e71266e0358e1f01aa01b4034806713f2265e2078ea2849301b4035806900ce265c1248e1f01aa27e24cbce1b1cfe167c73e4993818202f403580250b2a0c0c0c286e90aae271475082491cfd26166418cad0b3e32a2476c399051623b41734955930a247446680290152030405e80670b2a0d146418cad0b3e25524c2c91d119a261406080bd00ce00940b0816d060a061437485950aae2714656498f815202fc057801b22a20e3c14582e7134e454a4c2c8cd123a25fc03380a9068a32aa4bfd52d2b9125560e780a900d2019c4aa834502e125560e7892102ce449c033840f195d2486054806900ce563a48ec06d00d24cd448e886f815201ac034833f210621ba48ec0bd017e0dcc4aa891d01520d148a888ac923b02fc05e83730ace233401480a900d6019c28f83451dc647dca7086f3123a1c64284887b26be248248ec91d1289255605480bf015e1ccc335866f05ce0d141c9494b86ba3b5a48ec0a9017e02f4057806b00ce0c341b98e95194608ac124824b144a39e476392591df92446337865491e70bbc11383108ebb1d7418448cd919a23be1a280a891db269c10f48cd8a621ffa45bc5330fff02a4034806703ce05e23d5d52d24d91dce33889110d62520a3aec6e92641182e2af87fe8b4b158489c458f93ea066c6384569889e0f4a26cc537085d131637484c4898701b403491fb1942159c30542cd86be53f47bf42cb8cde1ce2137c47d116d080e0368069266a159c9ba40a9859a0cec16685a504de02a4105820309861bb437d83010432136416583c712aa2472165c2cb00da01ac45d89b911e6252c3b986631f424a0c33b86350c511366165822f117623cc33493e68987080c13784c311de18fc3d589be898709bc16688cd040602a42d282cd0a561eac31a8641144a1d7418092dc840702a4105826f059a0b2c00d8027043e0c041a48203137e2864295891d23064b744aa83b9098628ac1b08fc68987277c4f880c1017e02f403680690ce62884014858f0ad20dc426c8da48407006c01380a9043e099c166830104de16944768203135e130c332885e840719cc295918325ba28844e2820292f3141c81942038df6080c38c48ed8b4a1bec05482cd0602082c476891d12aa0ee44bc8a130cca3e6a4bcc6fb059619841b0909692ab21cc7d948ed8b4a1bec165801b004e02a410f8267041609bc036806b00ce26bc45d89b90cbe49cc16495d710be3e847ce887b110e24b41dc86770b863e343f484772b8610642989001214a52523d5c06d00ce14ac47640a98f5602a413785a5059a0b2c48e89b9119a0d8433086fb212d247603480670a562472054c2cd02be02f405781eb015225523aec2cd06921d744bf49558f5609bc2d282cb06c226e416681cf11760b241be87e310fe49cc466c349137d1eae165826f12aa0d842d288ef137e1bec0358067117622dc0148fb303b21eac15c88cc92ab14ac05e80af00d2019c092817303d602a6054951892974adc4794941a27a21f2498c48b290d1d7616682cb0692252c51544b98a6a147c4ef426f8b4a12e4137875c919b07cc1be475d8df61c6416583610eb909be25c826f0b4a01a403388cd1282073c0b98113126214149299602926324c4949494189720b2c1b092d8919b) (q (ReplayFast.packedGroup 6 0x4a6e0c7472bc536fe151933e9b7b0bcc99447ffa4c21ffa30ec9050c3936ce1ae92189b630d846d94abd9b620d7c1ac8abc9b6f0d8c5554b1586ba2c526dac35d16c936ce1ae8b609b630d8c56643e98e1a1b9c1f484c29b5f0eac6d5c059079d369e655927887d30fa43174cab87920f0465544bf897e131c24e81229b4b0d741b18a329b2b0d8c5804d9386ba0d8c5624d9186c62b8a6c7c35d06c22d9a6c4d3af0dd5361e1ae8363159135a628b8d689b0b0dfca0c941a9afb07348c34d7b892e15d47d54d7982f2352ca9c45f5843a17d26bbc3d507c2130a6b9d4910dd535b62988d6b8e9642726b4c4a10afe4efa6aec4a11ab9358e0f3817a92630d744984d5d8a3e4efa6adcbf10a0a302a6a9c6f90df62d026a5c17b01fe05e26a4c1250611287e9c58a1e9a8f1f543f493a49a8b086c10c8d3f1a87046c18442e18912078c17096629a83353c36986fb0dee3504a0649f1a76a27c26a0d3db16a933fe37b8cfe9a7f1b9c17a82f71a7b12048e74aa986c22aa2698c36306ba2b1a697c36106c62b5a695cb4f0a122ce2691d225038a347649e83049a2b0f241e084c29a0f050c3e34d05839a072427b49ff824a27fa681c12109850dfe386837e8fd70f5409f87ea95db45b45764cff8df21bec5a14c7398e60a3a67ec0e3052133ee2b1906e99f322347c690010b3a418267bc0e7221533d61b18a4299df0d8c55b4ceb86c60d8451a4ce18e920e4c1ca81dd05b1337607f950a847f48dc11f4ad98cd22b62655c26919550e3e0f3892b072a16f41c785c099b719d4a544cc59a7e2a6265ec215043a32ee1349554847f08fc153828e93bf3ba44ef4cafa4563fac2454cab82465462654c5cd295d32563348acc85a348dc1684c918d0e276263bc141065d2dbe5b7850716e504d609a8bb30a0a2ea2639d10b052131c607f83089353046c194485f842a21023adc9a90eb6217c14f4bdb8ba2048a58fc0b5018a07aa576c2570eb2108255fc48f27b52aee005841c95532b541ad8b6694570d841ae83631575289601a8023043d288e0f3947a943f4fbc60a4a19872a55a450bc14b065d284e179909e940b126c2b08c7d0202156a4fcc66b0d0a1afa4fac49b0dd5120e2418489019127c6a378be693bf29cc2838a7693bb567c26048278e8e0de41bb81cf0572209a4edc6f50ad63f6245dc26f117603224eac1010315273e0a386ae939b19a46bb49c98226248a4e2c2c3214926fe2af85c10b7a160c13742fba8e60d3209ec2fb027926e611c93f08f0f22bc3c349b586ce03224d7c663058e56d24d0c2f312460cec1c3830293370d84acb499389461faa4c7c35d2a2615ac0bf8cba8a2312642b1926f0a2233724c2c35d197925fe2af917a92e315fc2c049578cca4d324aac42d0ca525467c690752002159c49a9080928b15ac8384941a7d21f4c2b3893582fa4c2a498c17f24b524ae3a5928e924b4b543eb4921858e273248ec20b122f044c8e649019282423247fc68d0d1e0322477c6ef24cd1ec63d8933291db0cec46c48e1824a0c1a46cc1252021234e0598fb0919b039417448c185ca3b4a45dc1e90b81080607280988037006c10040cf8036033a357c01b0d5d22de00d8d789167006c6e648af8036371a311c01b0c4522b600d8f60912b006c6e2488b803643ca437c01b200d048e00d81228437006c10d486d8036455242fc01b1d15210600d8daa9043006c66244db8036136a309c01b0c25200600d886c8fff006c445431d80360c72082c01b02091ff600d93068fd7006c9f9425d803609723d5c01b0fd51e1e00d88208e3f006c38f400f8036003a3b9c01b23d91cb600d9344808f006c023471b80365332379c01b23251ace00d8d5c8c3b006cac445458036555a262c01b29dd0c9600d83248987006ca6144b9803652e224fc01b297d120600d872c88eb006c86a443b8036485221cc01b20a9109e00d91728767006c7e0438f803644aa1c6c01b21c90b6600d82d8870f006c44a432980363e8a064c01b019109be00d8480806f006c01b42698036127a124c1d92529080e1dd89350da21b4c67d92f0832f00c4a26409b8136095c029812e817f11e41dd8268817b006c7a540a98c1a4de4055406d84aa083a035c125230501a6400842680cf1d1c9d84029847251f200dc01b005202a429a8adc805302a400d8347003614d400d88b71e1600a40548fb900d215b403340698c82006a033c0a900363ccc7f889d5032e2684194811300ce273c2e2920880cf082c054801b0e8a1404805806700523c2c2b391fb11de1c9c7dc87070ada2754321864124a2276c8db89ce80cf02a400d83470a021ffa012c2a32441006e03588cd0052009400d88c10a0e1be438b887d102e019c08981250ff9019e03588cd0052009400d88c10a0e02fc054834500d2019c1d9402580d6006c054802503ce146c261826f11a6080c46c402581520d14012801b117600a4035801b00da01a428480bd115a4cd40e79036817b21bc05e4171843219d449540c1868a1d2c94540bf81520d1401486ed003601a403388bb11821be438b887d110a205c42191e50f56044c0b881cf116616a421d9540817b1bec45740af9e123a7c2fe8f2280d7006c47040278dd24532012c5150c39006e01387350e6e233401480a9068a23fc00d85010a3e0094aa2940f1202) (ReplayFast.packedGroup 6 0x2ba457a8503160d17d62fa86351aed2afe4ef8abe99b70834730488b868a222a2fcc2dd0ce60864822863f19b645c42fc4f4784824cb4a8b4f3d8c5a3cf44234f419e822cf27a2d39917e52cee59b91f116753d067a08b46918f0eec4634f439a2a555264fc0750606084464f4e7789064c123aacbff179a29c43aa8bb09c4739fc711866513e1388e38b887d102e580c334913d15dd353e10a8d1099ff19b41208e23030d21c64ef8d4e86f719843348a42849b30ac0ec8bcc826b28acad5813510e20dea09ad32b1c460b9467f871910fa21fc73b8135049939de3768a2b13be39dc6a747558eaa2b6a7a0c50316a539de3308d6114851d565988bd117762db417787030b8a1d549994d3d94562b6c9d38b0693bf277c54d8a890a0629fa55fcaa115122afc53f4d118de634f2438c2e51cee082c9968f4110e234427a0cbb115b62f4c3788f3f858a2732688cf371a222fe461886f1274d34461648f0f1a2139de172932b1cee388c4388bb11776140c5e448719f0e3cdc1648d1103b211e44384d11960e2d4c6888c2e86f729c41bd8aa69cef4cac711824d825e1024206824c826b1bb409a8f870cc239da79ec7cb29250dee54d8a7f148a29843d386f10cc60dea2c7c3c72aa905be0b6816f0b1d344611580931a2132363d08c8c8fe3105c20e84610fe13cde334866116253ba61b0835d16d917de77485f69e674f7425b4f31a8b621d2502c2b714093cbe5b381d917213cb66068bf323ca30aa795c3b7006d3c760498ae89e3709847404f0f88f24162785d49f006d3c1e3328c289ddb00fcb184ee987564b8263bc71f0ca90ede45783b68b2f51cc2cb83b318ed28169c495070aad208601b842d1041255632b808b017a255401b4123940a048a095cc0f02562fd2773c00b02ed3b963688e609dc311cc6844b6f8a763ddc2488bd68a0b2dbc282850916fd34ae37b86fb1a5535063328d409daf19943984ecda02e4d843328b669d8b1a142e994149cfb1bbcae64921a9ae51dc3f086770faa4ad49e042cd924230dc37782cc92430b343778e7d173a2c345e68921114d38ee1ac885d0e621f843ed93a4859b395c71d8e8d1d8a217443a87310fc2227c42587db25862c4c5e98b5d17460b348f44ec597a230e49038b109d870eec9bd860c9d1b2c3461b9207179938ee71d8b130cbe2c3272bce8d1cad3b060c185569d7f049c73246478bb6191a75ed4c126b53aee1b58ef08c8f02f4323808b0cad0ec61d88fc928913a4645785569d1b0d6c1af8b6c9d17031c9c64e5795960d6456d4c7f8cc2199461b44af90ee31fc8df884d095d193636892568c8f02f432686470172395a450c7010e7a41344504e8983ca05e273fc6651cfd0ede21683b687bb0eb41ee8d089d03579c1474e7f8cd22b8a73ecc37258630d273dcd3908823caa73ac52d098239be39a87269cd751e492b4e678cbe41b2732c2691b4d398e617856d182139863778fc29cbf19ac859865298fb00cc2b0842d18f928162168a048b6f48442db4e5d84ca003250bc1b91bfd1c1657a8b0715721c1482b4391942e0e4272cd2850c45395e2ec86571f921a42728c3df08392aeea0185568c570f841d58abb0c5539361dd8bf89c830eec1194b0b8cc219943348b0a9c77198c3338c36849f093c4c94e379a060c0a4f6c9ed04321b9c92a4e35854e26f263ac0931fc1264e2e989928b1f163c63a4e338cd61b224c9ce6f132600da3c1c0f90f0538b62e993ea879b070483e425d84ba0f32715d40f06e538a61b1934c9c4b08344e6449d8dd21274091830880d301a43be475b8eb64d02711d571197e4f0270ed023246a0e4a704d06920a1327e2618e0889771d1425d4c8da61a195a006c00d0ca90ac615882648b6f195c2db800d0bb23f2232bc6550cae023405e43d79c0e484433783d6884b0d1caf48424849b093464f8c8d049639d2126ce8d049a39aa3add2770eb5386e21e8e9c9c2b10dc74d431b818e02d470382e7063535e66bc83949af70d746bd4d89a04a409c1c942fd82260bf46c44e139b6621d2003c03d0076001a708c0d503b5383e02c805b0615383606393369c1730342ba8c1e9c13048c1824e07818e41ca702c0f10915380e382903499b30d140f38d7901810e661cc8cd90729334e66987889bef0eec2ef49718e22146c0a2897093af37dc5d544c78ac6131c4eb8747090a556492e92811f2137de2828bb49be305fc60e4def8cd24d32408c45110212c561b08b149b6f0d846db4deda7a62cda6f5c08b010e4992224c19b0891177e42488170bbe1b5c25b45278a4e04943ae4de78a124d4a68ed15f1a39361631a8d849bcb553c18444b9824a47021e6d3a9070a0f3425c4de381b201ca6a2c21924c238e418183c30796130a1a6c34d137e51ca439d2611a891d764398cab04221d723ffc219078e1ffa6f0c55f25fd376e12a93609bb3130c1814dd7a2fe281a6e9c2c315e537461628ace9b9f11e45b94dcd84963b1a6e5c25504f91ffe08f87ff045a1b9c03a4dc986b2477a101c5090405318e06f8c629983141cad1458781aa33021bfc63506fd00a62eb80288263161c09842898c820a225ffc6ed17fd371e191914683df1bfc0f744db8e1a136a42dc70310b5371623995ec902303644084dc38dca42f26d6c6331b5922a60d988a8911f128444740138366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5415c866f12ce0a4c04582551c6a423443e87d5045a422c09582ed0e5e197c1a791b8825738d4846887d102e503c37a822d0e2a0d1406081e7211614c47158e072286073437486e30dce349427c836d02f211dc9a483fb125a48147868ea30bfa04aa6a0cdd50cde25fc3a5940f052a0a3cab8825f05ee0c248818d41225d0bde89886e30dce0bdc32984fd001e4f5c3178645083539e61a2892a9c6b058ca7682dd0e9219cc36290dd110247326f8c6e70ca50dcea07831906e5276e7c6872f1e0e19848dc8b5712a237c21b9c37313b6058a6f8cb572a2630724edce35045a19bc7398df129ba4234441875f045a2e445ba84790f1214248e6908b13b619dc08d812105ea25545c54e73a11a21f43ea872f1e9e19845908b5726c20db473682550cee56fc7a84e3585ba43dc86e82552ae244c471a90f72ae20b7411694dd1ce538d6397822d211a21f43ea8e7926c238d45254e79845a39ce52d8e35868a32226f8d4dd1735259e3378a0086e7058c6f8822d113a1bd438a83450182079c845892b05520dcc37486e30dce0ae471a836d039a19dc2df8477269224b490294dd12cd37c6330865d12fe1cbc846887d0faa08b444e8b57173637c48404e6b9dca425a0b1d40f02c538b61f383d51c59279e16289e69cbf121443844c787761792243d1e1098d03d6243807b01e9388e044808d0ab1058e00c816295c72b8c580461b890a157caef4147828e186a648c5cd0cda196464893c0869b1b948b142e7a48a0d341734df78b2a53ec23986c49b830cfc4954dab828a05d26a4c23700193506058923a9a7b079c9e74abf83ce16fa309c3a72361079673c8e95048e3b1a0efc1df03ca1c7a2e8c13f0e250b5e0bd8177037a0522116c2d724c2184c11686e70b9e17447ac83088eab0d146a2461385ae19d493083cb0786184c74082611eb10b5e27582d689ff1d1cafe42d7920a058e38a8135826a058c55f86f50eaa423443d87cb1a7a35041998d4905ae0db4177870d07ce226c92f83110cee159c094822109fe1b943174d49a11a21f442483191b6635241018505158535261dd929a9a83255c69ec6f51b26425c5858d3d1a8619a455947559b4a1d5255fcabf15932b245158665211a221c3f48b0b1a7a35046a1d08d10f61f2c43e87d506da226c22f86930dea39b417793610622088c33491f89a83405ca028ab29a7b19a45624abf94561d5637a90970bef19946a042d7866639b4698416382c604bc1e183cb0986422a0b1c16314561bd438c836d10fa19dc3ea93c112d609549b0934d059b198416b4163945625ac0af934c826b058c69e8d49026a0b346408bff2402224c40e85f70e621d8ca3c82f50dce1b8c17691cd0a0a044c7ac8abf1e5a1d54a4995c120e20c4473186770442484a3aacb47167a331c5a945f7973a2dec5c383bb091e245c25b442b8abe155a166cc8124022ffca3c92570cee41c42b3842b059a14c424293cf1b82073c31c90610ea914161a281e7125603041038d7d279d081e3a58d4282c7352410391cd022634f437a8163211a21f42fb934c82c7423443e88171cfe058c3b086d70cd212dc1dd8aee840f04d43738d3d1a921ba417686e3040e2b22255c66b0d0a18e403342078dea14141038b0b095646926a0c669147d1416585865d14561c641b6889b10fa19dc2b387d50caa0954766834f25b2073c9e785051a823cba6a4c1350dd23d0a6a1c1e7073134f609a82f705ea12040974c8faa0639e2438c63913f112aeab886392d1904d66a1813482c71c643b0887d0cd221243068aee826b04d46a481632116242c9008c81085651e49008bff190239ac83886770ace0b342988639090a3702166cc810955058e6a48309026a422c090890b2b5634ac8d29571218a1a14335836b14561bd431c854d00ce0c0c4aa842d02ce058c87f8dab08424ecc64782cd10e134ae5158b0b26992b26515934c921719b48e845f79b6637dc6c9454d8d0a4694862957109fa18a2255c4ab1e9510ae5ff836b05ca3a3469587a71ce63e941068ada883b4f048d88265018e27620afc6690cc22b2209ad08b06121c4c20e85f7026a057c21587550c1612ae9008a2b17fe1532215ca2b0dea044c3058e23212d0b364ef8e7a82bf28ac1664135a1161c4c20e83090bee1734375830312d604bc9958405081219b42e6815f026a45142df842b095517de09380bd13e9153655f8d3d05863d72166c2cd16162ffc48544ab8a9a342220ec5f706121c4c6a4841d024202f4255441d86121c4c3228daf024202f4375819707620c0c0b38163083925be31f94108bef0c2438981250bed12ae37584ab032e25bc72f4f4f8cc22de23d3cf4f0f4d17de33685cd0bed2b8e2848ae28c1318246504f65815a02e417490f49ec719c431f90da9ea70eac7a94f61812629127afc361274d3d765ff8fa51e953d3e6008bd318023d3a695ca4514fe2a9c6958a7084ef0d7c13b8f5ba8ce50127acc11b024200da7abc6631eab0b1413c4f078cc23c1a3e9c3590fa534ae3789206973f34ac47b4b218cca198454f4967973e297c4b38b209a5734ac84b4f539b5658541844f518cca30ca5bccb951736080c5bc433386ba0cca7a7c2c515b53d361158b8c85af19a455b42af8ce602cc16b82af18e53d2e5d88bcd17922eec247850327b53d2631a93c29aef) (ReplayFast.packedGroup 6 0x1de623987789a633a6422d8ea08d5f1abc1c049d393a626cc3b08a1c9a1f57dc5174c85a022015c10a8c850649340e8ce90ad05213406319872499fb33f4161900499fb28fc1638a9e99b70adc9e043dd87ba3caa667c219229533066858b9c942f404450b914a869b1b7c1a64cbb85524d9a642c6e50b9e051e388849f028e00da5edccfd18e5180637e860095b3198456c4ae38eb2280c571422f8ce218fc4c5822f2a1e2f6a5b5c6630cf22daa63ec6410e512de63318b6ba48650da5b4c1f705a12d9e7e28e610b8a4c5a169c1f705a52cee3a49569026a387259cd093065d2c5e2b788e119a92c561ae8a6095c756ac0bd4abb8cd61c7c35f4a538dde419a2bfc56b0afe05fc7584a218e1e46947cf954c942f1c2c3a0920b0e4e054444049a38a6a402a440c2f31102268a4eec56d0dfe41c2257c6ef095d276e6678380930b1d043218724929f1bbc463493f8cf249aa269c6ff0ada134a012cc851a02388472580251ca524b62b0849b15752426377903891c305143e388950472420a448c66b18ed128e25180368d5f002caae45858cde339c8b342d3a97a48d436242b38a3605143e383e705a6420c15993831a0a08e42c286af019201e4744488f99ce4312440d023066921b638f8e768f1f56fc32c868d29c51d6e7708652872b410c1ca43dd87c20f72345c68b142e3592345c1b5036e3662343c66719b515fe0bf924e8a7b36ecae143b7876e2a42262d08b1a064732243c89106210ede4c78a5e823b177408e41a58d0a18e48d287490cd6058e90886c0823b04740b181a5011e085c108820b0cca1bd484692ed10fa170c42485e507720edc7b28cba876f26b465d41a5823a064e243808e82c7131408ec3190cca06949a6808f0416423443e88490bca0eec1dc8885108620ac08e86f525da1b5c2e1854d042e08449e48163066657ec1a2854507c20edca6e8b731b9e2dc42b58fb5032614f22a6c08f04161994846887d109217941dd8319211a21fc3768e12823b0474332808f041642349a693c910fa21242f283bb06320ccc0c0c68503010f9634583e5274104763358749011e082c332908d269a4f2443e88490bca0eec6d9929f023a34c20d2c1a50afe023c10b854d1eca084473284c48aff023c0d28487841628ac243454d834a19ac51084c58cca023c1058e6b0dea1c6443e88490bca0eec5be44878cca39aa0f4c523090d069618c808f041619940d286fb0e3221f442485e51cd60eec43d8f8d25da36cc33781e886670d745bb41e99cf20a0466541a5834a1994047820b1cd60ccc4b386650416423443e88490bca0eec4364047a4ee4c1414f93410d0e07a402341a5811e06943a58e5e834b082c37a866b144219949e48719167221f41dd951e826b18e43ad411d8c721532047c11d09d6023a087c42304aa1962047c661011e06942628135025608b40878d53096e1974397871925b221f44438d471e5d1316087822d026a19746a98719113621f444387d50fd213149d28b9b170237842ba8b8a898b2d045ab85751bc22d2225bcb41296a2d320d2c12b045a043c80b872f0939023e047811c826b04ac38a836b045a043c09a890929f2343a08ec12b045a043c6c7934c811f023c47084b70256043c047822d034a33ec397908d023a4b6443d81d91e5e276c6a18a94811f13ac047429583b24b62047c22d0256043c25b872f011e19a414a8e7325b207647978a951a862d3214ac72f021e08b457187f126a62aca047c4eb096e1974397908d110e1fa4047851b034a226c1b6837906ee159c33b81cf057216ec14a888127ae37c418441a58e2a49ec09a408f90fa1e3c32e872f025608b475a857f0abe02240be851b098a044c08d8121034a06a405e81cf011e16f42dd874723ae0a5458544c5a2c2379208ec10f045a2d3458e8985169219bc28a84990ac2460c8f0888f13ba047478d84c4896f043c095822d1b1e13ac095822d021e2cb424ecb6714d653743308d431795048e1dd84b6821f13ac087411f8ba61c6a087c95706c2255c1ae895702562c54496893f16fa28ac33786fb0e32220c3af88590e2a1cbc4a7811f16d63ab45b485d3021e55c4130849d1b4e2d943a684790f124a7c33b8b632b8633046d8411f8256253c4ab8b15125a24fc5be811f145619bc5298b69234a18e4342826102461532529c6fb0e32220c4a78a2b10b24e6c74983b90cee375424e9554927f1bec38c887d10921cbc1dd82030c1a24fc2f285df1b6a0d7436c8a2b0cde1bec38c887b0f9621f4402872f16d20684255844706222dac8cf82471f4124b61ae8a52916f09547be486d96762c5a3f8c66916011af61628e248c2b11dc2b386148c37126c63e44298e8e186a150c6391d890a2614482a0870b1ba445b437386ba402217cc6f10d790bde0db917c85b7037495d41cd820245120b2c2f910d9058e376954116f104ae1b994ed0e2a08b40b18e3502560bdc16d8dd5281e42646ea866f239a422c0e6811b02421b8c373829312aa194c04584fd098a3d6431784290c8a122c3f8816508350bde0b18dd50cde38d4a07822d0e2a0a5414795710399048e2b0812312aa0f241c241cda39a422c08d812112aa0bda095d4ed02c619bc4bf8e35281e08b438a8dd51a820b6c84c812b225e0bdc184412b82c63754a078715045a38d46a0909905b6)) (q (ReplayFast.packedGroup 6 0x30d40ef8b5b0a5230e432f86ef06ba565c43b8731113e21343ed936104aa332c3064529855630d437781df16b619941ae95c1111a19dc83a8ddb052111d6380894485570c6415542b58dde1af2155c2ab185e2c441b18bf70de22a9415a8c390cc621dc3af83938cc6279a15ac2ab185e2a945fb86f116220d8c0ef8b5b14521d2415a8345072606ac105820d211634fc61a43938cd21c043788363096222c42cd8c46856b0d141558c2f17ee1bc458883630cd2024c4ee8c110a3e2b8c69642ab83be14120f0c31917ed077e5d0835d281e082c0ef8219186a199418c8b6683bf503c105954502262a9419c8ba106ba2c44ad5809318863cfc61c87490357024c3348731139a1e5c15c9013035505a60b48a95153e2a0c2b69085114a210c99e4169952a2a0c8428a951506140c53c8169063229aa0b4ca9f15062a5445288430ada076423c85a6809b3bec77984cb1df1008e02685bb004605a435482ab2452107c2108471074a16ec3a385b921224c7c39b85291a4a21cc23a9615052505a601194ed0e8e16e42af87370a5216ec0e786770d923d8c321863917fe34f419d816916b22f3461a8b9d0e0651da0b4cee902d21bf42e281df118e2cf20efc1df1c5e1cf20efca7110b62db20b4cc2316b62e843328930804701343a385b90abe1cdc29485bb02d2008c69e8303060a052c3a386c9056a077c19782b7292d077e7b189a706d60c0c1828057242e28941e788d50725008e3a385b90e6e05a43648639009a157c2dd82f303c20dac0ef80231c1e235420c847107da553c0a5830b242e0e4e61e8ef083c30784a72839283bf0bcc3a385b90e6e05a43648cbf0dc626143748f63009a53b42dd89a72226322447281de82d301343a385290d524c7c69e841f084244d41d28e0f02e20f3a026c5bb02ba2364026816920220c140f386e90dc60dac77e86a90c7e444c4d3d5f503bd23662dd815d02d20c2a15ac611056a48ca45fc76b21f1217e26590e90fea209428748118dca1b9c08845198dee1462400c113039e04a40ba4245824a091473a47ab8e863e22389c663286d1b0e0a894e08d5b0d2475d46ab869250c466882f313b63dcc1c346a386922362344c5211b55187e3838d0080971c0402583108c3b492c842442f843208b2171c7070c6e4c0a156c33d0ba61c3c8088dd50b0a334402b8f0a848b1ba47fc41eb99fa2f2c53582c515a9018657e82c31521016e2b3842a804b0234338802526ee016c21790d12656031c05a80c508da324455d86c305021d24171405b8ce2009415686c30c9617cc3428b6903d601843389377004a0ab4361864b08da1a243428245011a19c42f9913b00b647543a0873510021eac19485570e26487426f84ed0d6601ec20f41eb8ce2009415686c30c9617cc046937710bd018601282ad0d8619c49bb864b0be60184046885e80c3009415686c30ce24ddc34291d50e82192c2f9913b0aa607ac38984c9048a4a843278735011a1a4c30e80f72b3a060c083871f019608649dc807b0a3e3aac30f86ab00c232cc7548d3b20f63ae2030c0610d451aae6c18c9d1db635c2351cc6f19c606e46b8406180c2353463c8da100862042030c061037204cc6b887851962326422880d08c3f34e476c8da31e6a3adc79c807f053206e4b0d461d8ce20ca42f94549800e01ca156d32b24220ab42a586a327810c7e2b68fec855b19c42e685f30b9a009415686ad0ce24ddc4fc86a30a9244ec02d808d0c3a00c43d58d3f063e17467ac9510863f03fc182831f0692174230ec08d06510ab633885cd29e9091601286710e8e1afc236864b227613fc4ec413b8ce213fa012d0d1074e023401296051081009604684610b9a4cac86889d9074e016c01288010f55009624485cd21a24cac23089d9004a1b84122821507de4ba4370840308c22764046872d055a155c39a9609090604ec27b95110e260c0419b42ad8306041c24184f72c121d043894245a04a07dc122872d24fe469439a8ec121c107ae37581fb021a1cb2012c6ab0c3a118486889d90aa24cac2e68d0d011a19c41f7840708061214244848329f61c7c63b82ad2c12098c45f87490e5a2bb40f5802509e25272012c0f70992359c75580251dbe32dc6d48c6d1ae1009675580250c3e04cc7e6876d217632d230fcc791b3e360430f8dbe8d574344b038e130d56269a709c0c32656173433886550432483a703c065010a11548294d3781fe0eac4374d359602076456a46a587c20f5216fc6a51fbd033e16f80ce82631d1c8d584850e6e381c31f8639261a016c02685310832289424287472772022c90880f50d8a1c7c0989668987b30f469a8d3698f732b429c8c7a9c0f1d1c0fc47f18cca1fc20fcc1f904ca4844344866b0d8137c62838f789bcb197c7984dd3817a194a484c48f121133de36c88b71995311e3789070852319cc16e829121ee33dc9824a03988e280c6204dd18ebe47626e7c66910b936ee1068a5081a303449064d49a46e3524168445b8f021fbc268845b2c1a4b3a6dac04100e6572c06a8e269b67065c0fd4da78186369a573cae705920b145664ae795ce0b0c5d74da781620ba2145c28b05c935066a08a3914ca0b1c5434d419a8237445dc4277858609da6ccc0c7219d359637786f114f1351e07782e89a8702c48af4d418592374a233c4670d21) (q (ReplayFast.packedGroup 6 0x3a9414e8093251a1024a5840a580363a742cf8e1f016202cc05a84270e45002675080a51d32002468980eb1c3e03442c08e9a81a3065c00bc0ef1d0a03a4649801b1d3a114405a843d0c9e3a5c74189d9002e22fc3db401784d60a641d3806504b2478c0f680171cd21cb4254819f01a206dc0dc8ddd020e35fa0cfd0630ed60f4c38184d122ba052c6bf40eb80fe019400d8e9d08a2032c0d980eb20a622fc649843d1d2e06162068ea281d7065c00d8e9d033e324c0758e8505323a0c3278184833f06cc0cb867700363a7422880b5189622fc41b8435087e10f474d8e9713b214dc2be86ff033e495a0cbcea5032e3a140758c9301de387c032801b1d3a09c433f87a9117e2032138cc931c3e01fc00d8e9d00261d9c87c419780fe019400d8e9d053a1a5c63182db101a387c3b580e904e100260528e9900ca3a8400d8e9d01ca038c7428e1f00123a6c04281971d4a0a7434b82da832f3a6c00d8e9d1d4210c474b8e9b010a038c70f81b301ca3a140708c9300ca006c74e85531d060a6444c819705b5154e02a8e9b01ca0384649801b1d3a154c30c8285261a17b47514619992632247768e688aa7006c74e845101961d9c3b887ef1026432c23f81978bf61a4cb1f400981c6387c0d980e51d0a019400d8e9d08a2032c00487710ed6204c9068c6301e100260718e1f03660394742806500363a7422880cb032e318c752864f1d06483400490630aa500260718e1f01c2324c0048fae8aa7006c74e80e51d0a318c7528451019611fc34980e1192621942fd963e832f038c70f80e11926006c74e80cb032e1b1a052c64d0d923a6c0528d13032f03940cb40a59d4219343648e9b014a324c0758197832e3a12052c6c91d36065c74280ef0149065e14e829901e303c475240a58d923a6c052801b1d3a11440658e1f21f21d9c3b88835102611fc27e85370afa132433f956b1d4a18642a981968e4710d46894703a96243ba364c01b1d3a10c42dc464d80363a7475084510c9a344c07080e501c63a1435e8c931c3e006c74e80cb0d8f017c406880b0ed6004c00180728d7b006c74e80cb08fe318c3498ea51d46183cb1f464d80363a7421e85b99d2e16be1f98ea28b03006c21a8e9c830b10d474d415188623a6a00dc0cb01ce03b46898c930076006c03940f3a2c235fa078c64f1d05006e00d80ed01e2387c0738d13016206446ee8d4b0309006e0788e1f00363a940a880e71a26066c6ab83f701e50e6e49e8ddc82a306cc0d88ea11d2a35fc270913681e73a643b3878100363a940768c9300be039c68980f31d0a054422a8d311d3616bc1cd84c909c235fc84792a11bb90e6e89b8e9482a31d9c3f7876b01a23a54741839b099244dc750845b02a235fa1cdd5310c9e3a6a167c9971d3d09c687c8c92803703cc742829d01da324c02f80e71a2600ec03f80f11c3e032c7d7876700363a8422f81b31089006e07680e71a2603c470f8c9300763ebc00d81978322377200dc76700363a5c0798e85053a03b4649805f01ce344c03f80f11c3e032c0cb8845036235fc21b949b1d35065e22e84591d321b1c74d401b81e63a1414e80ed1926017c0738d13007601fc0788e1f01960fbc74c845d08063ebc3b3876f0fde21143e48e95036606bc0d88ea11bba35fc00d8e6904e2074464482ce803703b4078817b020e02b400d84c909e213a41e9839b10dd006e08380ed01e202c4056911f1b8e0cac3b983ab03fa07ec00d854f032d061e0c394188a531bbc32f888c88731d04455434f858a08343d842ab868e246a13dc6410425086e320932a83eb1c04a9941e18a6a40320efd2d7138905b6383872282ab2e840f087e103be2c440aa816d1871077e0f087df1f1a1f843de81f5154a077c5e88359041a0b0c3348093186a550413d86cb04aa083e107873c82ab07843ef8f8d03ea082c0aa856709d642e20f0caa503be2f441ac89c5203645a45888c3903c230ba0facaa503be2f441ac81f51622271416187e10f7a31d20fac1df17a20d64514821b0ce6078461781d922d218743f087df18221f547c682ab184605542b385890b1642e439f84390daa0d3c12a9501051d05560ef8bd104ce1a4c0f08c2f03ea05f41ac91690fc20aac61181d90c3a30444ca873502aa294c1b58c3505e6173449c41f5a2d21f7c7c687e10faa42a48ee86d503ea3dec39f857123f10aae2b5817f1935086e55281df17a20d6461c901b0fc205b60b691f1186905b60ef8bd106b22a9461c901b0fc21ffc5fb86612b2d05560ef8bd102aa0d645d041558ce6086c94f8bf703c2055473184a10de2077c6178bd103b24e9c3328c350b9a53445ad870112422e820aad29f17ee30bc0ef8bd11df6076472a8e4f199a2d6c0aa816d18221c442c0421b83c230bc0ef8bd1184615ac5d0835902fe45a464d87e083c3086c0f08bf684371d1c2b191aa83c3086c61a84ad0dde077c5e8836103c219dc98b86650c9a23ba10dca2904363d8c15c81df17a20d840f0867703be2f4484a870128fe32a45ad41e18e8e19cc35a8ba103be2f4415c8de118461a4c13390a50fbe3e343f0882b0faa0d640bf91dd21521b6c36a81f5212a3e548fc41df97420aac0f081df0bf230e20efc2ab03c214a41ae81df16b61c0433092570e6219dc3ed8ddb278114a637887ff17ed07860f082ab0cde) (ReplayFast.packedGroup 6 0x35fc08180f101b206e4000845b2649002607080b11d2e00240e7818502f100260d98e9d01ba038474f859b01623a5c001814d1926017c03b87a90d2645c4689807f007643e4004876706ea0144009407783660374406880f0d8e1dac3ce90f900ee56447088d13057a39a48348e848213040481081c51d29040e0ae8c92816302c474e40ef9a2603a6001912e81cb100475140e380de05e2070c0eb1d3a02b600180ad1d2d02c600180ad887a44bc6894051852e0b041748e84809f052c70f403f809e132c2678ea11afe052c70f81911bba10d401f404f8fe6005c7e688251d36142c2d0859b1c3e3a8483b8ddd0296423c6bf4039abaa143200dc4cf002f574c87c400582ae35fa001c0391a260384649805f01ca3a140028ea1009e387c0d9801b1d3a167c00b84510006032c05880ad1d0601441428c8921761d9c3b687710f3a204c8f781db0f523774160904e815b017c0d9859f08a2020c14c9111241a0b6c3ce876b03b60b2485d4051800602cc028403980363a7421e8e97002e006c74e80b5086a00e2028c20504c9013e05880b3016a109c689801700363a7421e84351d2e00e64ec8e9a802f000c00b8ddd0072344c0ca8d570322387c07780e9000a1ba42ab873508564c2c371814b05fe05846448e9f2a9e1c9c4ef4039800a000c37480170aba377405680e31c3e063c6ab8051085a130a00bcd430005001601c8d13009e387c0818ddd031e355c0288003000a3a5c00b801b1d3a02b42188e9b075a130a081c0051d2e006c0018e9d021a4d0c0a84005800a324c0708d130073000c0278e1f016206448af8ddc800b013c0378103000a05e2007c18f1bb900160278e1f020635fc0d8805f0006006c74e80cb07e23a6422781ed01ca3a1401c876b241a3a0c1028005010a020474d8ddd021a003a002c003009e387c1f88e9903da0394742805f020635fc0d8801b1d3a113c06580390ed6483474180050dd23a540168ea5244a371201cc06f0006006c74e80cb00e6186401e80388207000c00280b102120bcc0a4404f809e3a5c05680b5016610ec74280b1084e344c0748c9300061b8c374801b1d3a43e43b387b3086a3a6c1d390771bba06546ab810300b200dc43782051cd2478c741404f816a02cc058842704d5001600d8e9d0992013c74b819f1926572c3b387ef0f02441474c84dd09de3a7c6bf80051d29067e02782711d2d013e00d8e9d009e065e22780f18b5e3a62027c4c90006006c74e8e95009e3a7c26e84e11d3235fc2058c930fe63f340cb404f9d2a03c428080030dc61ba4056804f033e13ec1d2849f2051067e0cf800281e33a540018c9301e235fc0cfc323205103c600d8e9d01e2387c2d080cb189606c4002878b0f0a3f34409879b0eda34840ed90bb03331984743400581e2387c0d884c900363a74065912110f20c34002836b06ea0022078c4c9000602d405880b3084e344c87c87670f0203c46bf8197a11e48946ee40f180060c8c0f1914e807f41dc74d403985fe355a004c5a120f23eba001c01b1d3a0024001803f00723a5201fc453089e11347528e991d36139c27689488073000c0cc8d13033e3a5c02a80f11d3e065c64980e31c3e006c74e85a101ca3a14004803921861a4c34b8ea51d4644741d486068073000c264819f1d2e066468980e31c3e065c649800900363a740568005007a00fc6ab8e6900723a642c38d7f09e213a469b4039800613240cf8e970332344c0718e1f01ca065c6498009019613bc1f98d7f296606c46b84003833e3a5c0788e9f032e324c0cc8d1301c6387c00d8e9d0b420394742805f0012032c05880ad08123a64227843f1d4a0a7434b8c6300ba430c4058d7f000600f401f8845223e355c7348e95035e03fc1958ddd075621bc2a78038887f006c0cc8d1301e2038c0048e95016a02c4a3990fd0abe17043a590c8881316e40cfc0f11d3e065c64981991a26038c70f801b1d3a16840728e8500120ee400b8db50eda1dc43ce881318c610c47528e9b075a1af40538e1106ea3a548a793192292183c2104199815a02d400480b3033e387c21d8e85032e324c2b3801b1d3a312c21a843f087a3a6c74b83a720ee37742048ea508a60a7434b90f90ece1fec34186fd033241c2204c00900363a7421a8e9b087a3a5cac28d0d2c0e067c70f86491d2a50fc502419f833e00221fec43d1d2d065e0708d1301d2387c004801b1d3a065c138c0e104d709c468940f181e2344c1358e9704e3006c70d426b881602b405a8009016603c40f68e1f08763a146498d1300363a7421e8e9704d61dac204870284d700240788d1300363a7421a8e9b087a3a5c1d390771bba343405680b50166029474c81ed1c3e10ec742844f00ca45bc26f84e10dd635fc32581b5138e3a920f6cd13033f006c74e843d032f3a5c083c191086a3774ac38e9a81e3002405280171d2e03ae2048ea2802f039474280e11926006c74e8e99089e032c020916500e617ec3b387710ed6204c00b86930d2e3a9488e8e94802f006c74e87ef220a13240718e1f01ca3a142278065019610c423f8e9b0b320c5c6ee8081035e00b490680f08013006c74e8ea10012166c74f801701a33a64052c3fd1d45005e05880b3016a006c74e8ea10b3e387c2138d1301d2324c01d80ef1d0a166c74f80a51d3611e421e80171d2e)))) (q (q (ReplayFast.packedGroup 6 0x3a01dc0131d2e003c01d87672b96017201dc4c900263a5c00787ef0f02441474c84dd01de3a8201cd2cf09a21e2c3fc9124802703ac007c0131a26003c02480cc801f00ec75080131a263a7c2118c93001e010c06b8e9d1d0a040c8348e99099600046ab90bf011e3a5c258803921d100ee0098d13000602640008d57014e3a5c022803b1bba03ec04080131a26000c13380d30092014c6498e6900be063c70f831d052e097c74181f104b21edc3b587532b960e740838e9c81a7004c68980cd8006025a053c01301d2344a01dc10d0026344c211803b1d3a44c4021cc9301b2003a01dc0131a26108c00181091d4200ec2a5913122da324c00780d701aa3a1470f866f22a216d4997403b80264f5c68940138002355c009819b1c3d004e0008d57002606546ee40138076324c74f80431d3243e43b688250ed21fb43b387ef0846004c75080011aae154405385911f7a3a5c26484b1073a4494991850d077e117428c40a7884600ec0098ea10aa2324c74f80431d3211ac06680011aae3a740d0949b1f9604cc6bf4043884600ec0098ea1075a039201dc03b07f600ec1fa80f08077010c74b84070075010e74f81531afe10f474c80011aae12c40e780431896133c0698149224a029c3c1414989621fd4412850b088206847fb40d3aa7a3f3c874403b9d323a7c0008d571d3a034c0ca81a11bba054c6bf813302923a842cd803a829315442358fca8267166401d810d9d4204262a893430066554a01dc4cf089e116c405882308fe24a4287401399260334007ce9f1d3602340008d57192600f402f800300263a742cd845100e6430c3b3876d0fde1e04412953d1afe04340848e97096243a42858e99099213f48c1800f01920a5c2bd803b13562112086c7ef1d3611a42368e991d4a132c33c8cde8213004c6498e9f1d3a00046ab803d00e61d9c3f7859b08a2430c2d78e99099615a41ec83a30c01003e0008d57037a070c00740138002355c649803d00e61d9c3f780131d3e3a5c87481079d32040e1fc8ea281e7574c03940f187fa3a72072d07701ca3772077c0011aae132427295db1afd03a6001917081cb00040ca8d5681c7116c07940b1856e3a5201dc5af007502b60008d570382071c007c00f1c3d01760b58c92807714c401d405982a23a7201dc0011aae00ec6bf80f91d2e3a7474f80e51926572c3b4877f259500ee01d81531d2e3a7400085990006324cae587710842204c2188e9b011a11a4ab590ed0c1e18e47528c631ac63a1415295bf05c900ee00080e502f5005637187aa8003000c8978d13000235fc0a58e1f032245846ee4001823604a40008059192600ec74c80151d2e0fec058405981e2038a000c0151d2e000402c8ea10b6602c202cc0591bba03c474f92271f9a1db4077810280b3455c02c80f1025200ec74c80010b760fec0bc4059825200ec74c80151d2e03c49a18e9b00b205e41fd804e80b3005474b80010b66013e2188e9c807f01047d7403b802a3a5c001912f1a263854001912f1a2600ec74e83d1000200fc6bf804f1a6216cc70f81912b6e377201fc0f11d3e005474b814d192643e43b387ef21d200fa027c0f11d3e005474b80010b32133c89287f51f9a20e48478ddd02024d0c75081b90afa14dc0c5403b815a00560788e9f00021664001803b22e2157c68985af1d32013c74d85912c0e1ee474e8ea10b7634c475280d3099606ec0a58ddd0d1635fc20a80fd002a33b4405867b08fd013e001803b22e2344c000855f009e324c0ae8e1f032204246ee404f800600ec8b88d1301e23a7c000801709963a8408685ab1d3900ee0788e9f000216bc74c803b1d3a42fc689804f1d36016464980170996133c7508d7f0b66072c70f81910735016601d84071d39013e078803b1d3a101c64983a7011a42fc68985af1d32016474f90f90ece1db43c08825009e12b41e7840526560ca407f81011afe3774267908e809f03c474f80010b3255f42858d7f099600fe07f814b1d424d0c02e403b8b5e3a640788e9f0006113c01d880d10161dac8978d1321f2324c0a6815d1afe387c26781b1002900ee2d78e99007e041c0788e9f08ee016400085990076324c074810d1a263a6c87c83cf0eda107c41285ed011e143c26584cf1d4235fc83b804e80bb37740c88e1e807716bc74c80f11d3e113c23b80010b3205340ae8d7f1ad6387c2e084cf00ba06c406e91190e8e0a5c00a8799255e0b0401d41078006041a086c0e90e4503be87c80ee807f000c01f8107874e3a6c8b88722807f12b474c8185192603c474f80e9007e344a078c531000101462038c92809f37740c8804e8003000c897800100a2324c070c4131d450146689807f0002038423080511d2e000c02f90f9019a1d9c3b587ef1d46103c1fc8e9f1d3243a4750848b0d621aec35b86a71d0a3a9414e845d20a644940d684c91bed03860288e971d3603a421b8d1280a30004009c4051d45002623292a2800302c474b8e9d0026052c6bf819700123a8400980e11d3e000426484cf1d3211bca4c4001802603c474c8001036a0142078c0b10b7101468ab8ddc8003038474f8e9d000200543b380511bc6324a028c15d002500ee98d8e84802b1fbc3c083d3002a04ca009ce9d1c3e002475080b11d2e03a40838d1280133a740708e9f01623a5c0048e1f0296) (ReplayFast.packedGroup 6 0x17c203bc093188101ce3859422809f423444387e90e5e3dd41b640438e9e17f494887f6807b452c10b821120220bcc3858a17023614d470c87272a0222041d88733029a05046f58773083200f491b82851a060cc201ed14b042e00f432b82b708cd00f68a5821704220bcc19894bd0cad00ee01e8043067a268c5d48a1717d600ec5708043007a0cf4667804f17cd016632f952100931f8480d4043966a0124a758043007a0d1c02acf470001014e3208424809300f41558042808b0fc46d6404380922fac01e82e317d2014c5f3803b15c2010c022405380762b8410c804917d6461401e4049966a00f401d8ae100a62f9c33a82192ae60122029cba9009f29dc164865f0dde56d45b9404997d253ac97c4043807a2cd499694eb0692000201ec04317ce2fb401e811c80872fb401d842f15c100f65f68043175200ec570803d0092255a021c04306ba2dca021c03b15c2010c5f5804f03022fa2027cbed0dee00ec570842f281e2f9c1058a08808700ec5708bed269a197c01ec42f17cd00ee01e8beb0cc62dcc1ad80550076013c4d18ba88077014c01e8beb0cc600ec43a804f17522cd437686ef17da2f9c1558cff0c8253ac626403b809e2ea459a826710fe212c9398bed05560d1c5f494eb1e8e4f94320803a807b29dc02c8be70cce083401e8bed00a639aa01ec04f17520d1c4c2870b007a010c59a4059809e2ea43a4867100b218f41a08b35055653acadd803a80bb503c19c856f0006353a02ccbed0dea19a484b805386b62dca027c04f17ce1bbc33493e714ed013ea16804f166a2dcc1af8701212a01b43b2404f96e60d7c0278beb0cc6014c02ad34d17d9014e0278beb058e0dd4133833d05ca313c4d7404f809e29dc1af95b924162f9c5f480518b8a1a1a027cbed03be29da022cba916e60d640228beb1daa14a2022ca77008a2fb42758b351cda2dca024c35916e501166688ba9166a19cc37786651c762dca021c7070cd229dca758643189a00ec9f38ba880770d2c1a3803a807b1c1c3a086430cd656ea01cd3df10f900ae015837f26562414642402ba65613240fb802b0bf60f9c6c2830d007202240468f151e1a3804abd87f51f9a04e46cd83271df900e601585cb265607dc1928d8480574cac99692330172321200dc71b13790016002932a802f00144b78d1b07ea0f2c20586e71942005c63886f2802f00144b7840b1a360fd46508671045a57fc0458087052624540ac826c800b241486883c30652002c1bf90d10bd217bc00283f5081600cc0158031027e4cd4aa3875b20ee1b8c23589d91eb248b2009c02b0062273a004c34500050016868840b07ea00cc0158031027e01ec99a95470ba2071c83b871f2361000e019802b00621512000c0010b7200040028e9b0862040c74e40018036002474c80131c3e001474d80011aae000c74e8153192600f406c80f28007006c0098e1f0012001474d8e990002355c00181531926055c74f80171a2654c485f87f51d2e2094258850d2216023a00dc0131c3e00240de8e99099200e474f84cb1d420114021801a808b3a6401c8e9f09963a840098e1f0b66010c74e40398026387c0ab8008803753ec74e40098002355c6bf80f9000a3a6c74c84550026387c0218e9d00363a5c21b8d132262324c01c8ea1038216cc0048045224a1fd43fc8fcd0ee2027ca74401b9afe010c74e8e9901d2344c02880051d36100c00d8e9e8087001474d80131c3e10d42188d1321223a5a009c0131a26000c02191711d2d010e0028e9b009e010c0d980051d3600046ab80531d2e011402a804908220fdc6498e9901aa01cc3b58e06809300046ab818f1bba016429b818d009101660028e9b010a014c74b804308ae06cc02a8e9f007e324c0008d570962167402e882300b2142a02ec0051d3602140298e970086115c0d98055007e324c41a88a900b30fec2088e9909963a7a02ac0550086040c74c84cb059d01560508055192600046ab80531d2e01140028e9b0086115c03987670eda1fbc41291251d320fdc74f859d23e501560028e9b00a63a5c1cf80430002355c1fd84111d32250c74f40538002355c0cd90bf1a25010e0028e9b008611542268e991d3a014c1f78e9680a73a840028e9b0086116475280011aae112c00184371a26063c0438ddd038e02c40644049800227aa021c0431d2900fe02f80d5205a00fa021c03b039e00040bd80e100763a7c75080051d3600046ab80031d3a004c2d08d13010e0ecc7528043192600f42188faf21863a5c3b3869700aa1ecc7428095050641a41338e831cd207c495540439d3a001474d818511d100ee07589971d2e001402c400f8c6e10e2002c00f1a26001470f80138002066c6ab400f800a387c0098e9700763a7406e800f089611a4235846d1d323a84752859f2262324c8b280770659003e01d8e9d000a387c0098e97001e00046ab80430092132426e84e11d3235fc22791251f9e54a2024c043000a387c0008d57015a063c8638ddc8087001470f803b1d3a004c74b80011aae3a840c791311bba324cae587670086038c74c4043814a003a01dc997001d00160078997001e3a74068800f000a113c007803b0092004c74b80431926572c3b387810ed6036402f8003259e3a842d88317063a377414b8081036a414a024c0011aae03e4002404382d6)) (q (ReplayFast.packedGroup 6 0x994513826b184d09c61328add0416123c32f826c84d7402c0608e791afa09aa136c3bb288e048a135c1e70e8a1cac924900b0b76104c6bc42658e8a1c9c371908684b31d141a387270dc60c140898a26848b30346608c1e84831d2c0f38e7901820aa417341d781761ff43bc415982b22922021c2a3008501761ad805c81db0b241618b0481cf0d648304069a83e28f2032c3491c31017e1ae856d0dfe1984838866108f2090433f867d0b321324349805f0b1a48c429b80e703ae074c03290fd18b90196235846f18ca317c0428065074201a2073c4790dfe15b4a9185a680bf198423c82410cfe19f433c85990ada1a4c634805f1892169c702883f08c611844158c6118ce362c1d090d72af5017e2cc81d703a6017c231846118c2319c1d0808507fd017e245922b01da039c6298c3b188a017c87c876b138d09062b686ff1fb5081631d872883eb1c1c80e41f18dde43320f6c563195612fa0efc0a723621d241b5802483170864668403d867a00f20acc1d9148d055e0ec8a6c807302a45378073149e05645538039153214d41a48157150e062c53e89ff076d062e6668a2710021352054c159154e00e454c82ab1fe22a8c543818b153e171418c8a7d0a0602a20c5c15928722a9a039c159154e268c0394185990a172c192407394de06145438159154e14840ac8aa719a229bc0c28a8711ba01cca8086330d55061601c8a9903b20d841bc910f0fbd05660ac8a87007252d454c4159807223740ac8a6f068a0c6458b8cc5023a2a7c116821919ea0dec47b415980722a641b08294807305640c28a6f03162a9c376811d153e08b4217820b148600e44e6418b8316297a0edc5230eb9004e00f8012830f32fc0c341c386861a220dec6f91be106ee4d68890832b0d7c0ca41b98bae26e20dac4730b2d05be2ea862a82cf059c0b741b18e9622ea0d7c7351115067e3808920832f0d644a041958cc646320c8c21d1a9d063e2e986468317062c548817f0692045ca2f8a8683171d5c53e86f102b229bc0c2836103162a9c08e8a9f045a0864521803906f63e920c5c75714fa1bc40ac8a6f0abe0d843a18533069246f45188727170a19742f5820b0e0e21d454f93d1154506160c28f8b154e423444387e910f63e3443f86ed12e22a1c0ac8a6f11b6235c52f94d706da405485281d103aa15e414e8107205d0616548815914de297c0bf945f150e062c0c283728317073c28d833b0d5e13aa0c2c1130a36051419d84eb1dce0e020b6c743022e058e5c285331f1655d42de84131d79058619f8f2082b3237418c834514fa24ac37882b902b22a9c047820b139a290c2178a9f023a0eec58b8775150d05660f3853111ba1d2c1a2892b01820aa44df8a91063229f47f88f8b150e293c2ba894b14bd055e7f1834928aa18ec55181171532037454f8709061a03ec53e81572002227c42485fe82af3f8c38480fb14fa03742b3856b152212849b483f3153e0dd41dd86ac82a30d245184149a6c21cf412a8677052104ee3ea88b6827311e48e94133867a285a053c0a72655049ea478b52821f05fc001410d8d964252084c17f1fce477207cd6030075021e390866d010d01b638c887d11061ef43af886100da4502078c231021e08ca075c3c31195017633188928073099c1bd826706be4d343d3400392c600e45b280f1172e000c5c8811d2a8a0ce4a07856f211a044c105887d109201749ac831900761d844708b7e80bb00e45b280f1172e000c5c8811d211a21f443d8f8d102e551408983390dea258c3a4866b162e2dfcb01803b0e7e4a7c0754003800603c45cb908d10fe21f40868ac30cd21bb401c8b6512c60c6401d805d1d1e361cacb400381e22e5c1168215043a00e45b2896301f22e4c31a834500061204868410786c602c207cc0f1172e296458d822d042a00e45b285fb045609041a2800081e300e45b282ab17260d1c52c89a3163601167a38088807329641ba803902122e440938b97008a190c07c80f1172503e652c80451fc62dfc32185fb0b8a041c01d80a90a0203e2093c109172200e408e410982120436217821904362e5a084ca5906ea2b0c64b82c30cd24d345cb8289127600ea01cc37502122e5c01c8b91085e2b0c64b8dee80730d840848b97211a13ac19d82f312c600e45619011070e044c09285d9286600ec3b08b7e82130cf40848cd1041638645c8833d0e1626145ca906b1725042652c833d0e1626145ca82c906ea351432088c081e718cc9e14045808a03ca083c10701e62962083c52d0c8603e61a48336808b040c0228b9116ca0d8407c41038e8218dc33586852202565436040458c6601149e18ac305ca2d94161836b1db903ee1a4824481f32d9402c8b9481e72e5458d81f5172501167f28671008a4fb2078c53501df0d247db40eb8aea2e22074c67927f502860508ab881cb17344c540e385621072070c2c92b69037632095fe81ab18cc0b640d3a9ee2332068c6f124ad0336a7985f280cf019c7b140b18cd221d2033c63f0162173433885f100ce04ec3dc40b18b9a19c432c91b10d52484499540ad9b9a328a053c66b02c64f02052d39f24fd02866dd8b58800b4cac10a800509023944194409f8dfe15b462340998dde3f1444988ef0416207494340958a461d740938ebf006a08446ec408984560002043c5cb008a) (q (ReplayFast.packedGroup 6 0x214195806705b6261c4cc80d522ee20c445280f32586068a06ac06701122664081898700921d0c040897b0646149484480d506390b6e024832b00ce0204042807f01060d8417582db065a477408487d90faa12343ca87e10352044c7dd89bb203622f2196c0490e860b2c2b1895285b70bac1b080670112020404286f122ee20cc41487db23fe0b6a175c36100ce040c040808313de231419689a50de247fc83a82ea865b040c03389ef00921d0c29280d5258a068a195c103065627a40448103130e0d8402487430596158c19689a4865701243a1808501060cdc195834b0596158c4d88491021225921a5c3610102021403f86ef0cca0c9c44688930f2e20a440481a70a7e11141a0c1cf0ace11dc2df432b81120204042807f13220c8c332917707760cac417433780921d0c0448081010a01fc2a1882f100e0b2c2b18337132246cc4bd4337810202142a18831114a15d424b8083021240047c58918864702244bd807b13010b9e04482e706ba0d844a642e7820601240448081010a01fc1738987234e20cc3cb81a9022650c448f898f12990b9e044810322fe0b9c3c641038646022419b8999020646043308803100e41d44a6808101060d741aa86cf10ed0cde04483230cde01243a0929f12f625341ae832d295a2642196c08500fe19941dd91d90657201c223432382060204041836122fe1e343cb907523ba0c9c4b2810300920204041917f0f1a41d48ee8323295a25b2193c6ef1dad0c8e081917f0f26201c8c042778dde4d3a081c66f0092022408183231319040e337804902060c8c00141038102020c8ee81030102020c8ee87d50fc20d64337804904ee0c8e3a195fc84ef406c46441038fb21e541ac866f0092020403f82770646378446481a9022650c449781031b92068a191d5fd140d0b6e040808312da47744cc42778e821d0c503404984ee28b4044899d06c225cc19187d50092238a13bc089133a09dc505917f0f1a41d416d42778112267419389f300ce286c0418de111c6244c106866704ed0c9e3a3832710661f6c16d4327810202148bb853f0a8227042b384970a222782191c089133a020404191dc863b19e40d143178e0e4d5217fc081010a020c4c689e5000600ec9be91dc85cf0204041907505ce261c175d1dd12b90b9e4148081010a469a152d5e90e49022604482a5056f14bc05442a5856e0a9448942b78112259c33789c1056e1f6416dc973059f0204041835d06a50ade044874b0102021441891772bfa27ca044c2cf010a020415b8089058227cc18c89c122ee20c4452882d103201f41a29001128e551458b811323ca2782167c2b701120b042b589f28113282c1a382ab13463d1c46481a3011224ba15bc2b7058314d405442b794160a9448982b70102021403f82cf145a465440190750582286c6a2833912e6251c1ae90808583021403f9195100e1bbc16042cf854a244c15b808500fe225c2fc89c114362ffc1dd8447100e0b0643b835d12e50ade3308665145a21cc50d42a58cd20d8c040807f01060c644e086f10e621e5c3e181a9123a09f214cd27701150a5e1ac8f7f2396406c43141eb85e6503c19c9569203105ce3338e288223044408e8665011e082c7358c97040623b455e4111955204445808ad51a6a1bd40b981eb052e45a456242978fc621fc9dd8cc916120a8457741738dda0df485887e10fc6141c42e887f15de2c2c9dd82a1161104463348aa9269902fe1b289b4811b19e405f408b8116023405c80bb248d033e33982dd17b64d0203dc49900f6555205bc035052d01ee24c901f11da0f04337831920de158c2b084bd052e01ec06780b72aa6044458f8fca8223144c24c927102e60fd4650875a819f04fc0a78036816f126428993bf00f641bc2b0866f07823efc99a829509fa0f8c12f86910ca501ee83785610ac623b403d80b7017626b42c986df029e138a03dc3c120de158414b84bd0e6a19bc24c901f0a2600dc09f80cf02e63454203840d07ea01ec08886bf09ee071c38f40cf8782126480f906f0ac20a5c01b813f097a158c39a83190cde144c58f88d313b20a6432983cd266a3e9c27183f31c66033ca8842999f7e321c40842978cde176c13082958caa471c32c429194e23d7c54d428387c6551c25184fa84d7183436b812281530d1c05442658cc219945ab4259894a35ca0ffc2eb09ed02a63a2872b0c8609ac12c8add041607fc3a280a920d61cac32084bb20163d1c924826501122a0a132c25915ba082c0ff8745015241ac39586410976402c7a3826506320a0c513808914f10a0e0448a9484b32b7410581ff0e8a02a483586790e561904924900b168209ac5a6942b11461d7c3c440a995ba0a0c18c80a90e8a1cac1358641185102a605487450e56190412c8bf0850707fc2e2820b0e8a1c9c50782718cca3982054c1ff0e8a12ec924900b168a3d1c04480a883ff09ac3a287270dc60c140ff8271024a00ea138c2710e8a1cac32181ff09760a0c5fa805f16ed0a0e3a287270dc63fca138c1ff0e8a12ec924831917b107fe1388745249212ec3958643181e1904604865f15ba082c54282650e4e1b7c1dd85df0bca21a4427880904d6300c1c9878908862bc433b842303fd09c613287450e5612ec2478add0c861904105827118663d441364271897609c43a2872b0c82) (ReplayFast.packedGroup 6 0x1512104c217243d07fe74590fc83a714c412041c39856263c5ce41a99c6e47320b5c41b02d6105a07dc0fb024a25a20d3c56b0aea2cfa00fc01f0011068e0c8821d001106563a0863d054906363a093cc830b01845e14175983651d460a416da87650a4568407580ea09a20a8c211047209841044147845604161a4805482070d1402a40f3868e0aac02a40cf9dd6092c7574089875a0ed4317408587160b92041cc27152a08ac5a6407f94ea3e2c4d18ba716e201fc5ea8fe301ba2f8c5ef80818dde197c070407f974e00ec01e8adf05860c7a03ec905024a0f1c65e825c80bb1bc4398404986c60142023c00f096612542499046802b1bd40e9857312c1003e007887d008d003e02e800f002a10bc03e807f024a082c3ea804910562124040808500f619944ac85e50a860ee42d2895c80ff023c007401581121f5402487bd002a01fc03e88eb0dba22d2024c0150102020c02440898f7a0054007807f010608b4105807d11d6532c45a407d8faa0b3a02ec00f002a1bb402e808900fa08b4483835f1b9d01f604087bd041601f43ea801501060542044c0810faa00540078083085e012203ec01500fe020c1af960a80bb201408287d5002a020404191dd12a501268ee89648027063400981fe802b0054023d08d001d005600a800f010201fc43e88490f7a012404480f30e92011c03e811d0672503caa28b3b00ba2ce406782851a4633c203ec7d512ca040c49b954502260ce43a4807d0cd6182c94f89fb162e26c451389d0820b021403f91b2808f21f441587d51092003c095800f01020214082896512ba04748d3856f067255140238002820b082c040808501060d4c1ab872f0db21b6c2f0854113d1011e0408083090a2754023930d1bbd03ce0078a15023a503c105896d00fe020c0798211161624341ad827c81e7003c50a811d281e15bc10f866501e5022643e887f020a02244b6800f0ade10bca079545042a051a044c00f10fa21fc08287bd00fe020c2b7842f281e55141058215028e0224486414780fa1d24688863f020207e46f44105801e10bc3ea87bd001e1bb4082810711d50416007822d0416041408188e6820b01fc041808986b6582a024c015009221f4007811d0faa022449b89650207020404191788113003c217800f023a040c99d808911fa0214040887d105645dc47a880523022804481408990fa2014044410390fa1ef403f80830cc6040c105836304f9040e095800e8093005443e88490092197c02e80f380fa0204042856f06720bcca0795450422082c8f485e10346170c38786eb01aa0e146fc40d58e1e527c673803680bb1774040807f010615bc19c940f2a8a4c3468c8ddf205624f2024c87d105620143de800f00fa0204042805d067210bca07820b00924cec0c288f90a8623f4044c97f2302240a024c07f0106198c024827d06b622d202ec7bd00fe020ca0788cf04163d5caa28113281e0bcc19c856f00fa241c99d821100ba550c311824f020a17640a3405d9056205c04080850a8627a44bf89fb23ca0c644d8404980fe020c7aa4015801e01fc041801513320174478866311720b14846887d0f7a09e4105820d0091017600780151332253421789910cbe5372024c22d132100560078015131a019c4c8866529ba253200ac00f009223c400a897b0a12003c217890113210126007808f04161bb40418230802b003c21788ed023a2642007c0f30112003c48f80d511e2020400a878d20ea533c4a640158112035407988f106c6020403f805d131a005408981a8802b0054024405d811203cc0248349001e247c06a88f106c6020403f8083034e06a40e7811306d625349b0898f0fb6261c4539085200226042b3859d0b3e1c24250852109ea3cd41fd817a801f022406a80f311e20d8c024808100fe3e2c1a1898d00ba069c0d481cf0226070c4c088b9129a017c4cc800f136e068c028899080bb1e3441487911032022407980491f1626340408085234e261c08180f301120124351897b0de21e4c3df879506860354478836300fe020c183894d0416017413e89990cce26dc4c841038226022407980491f16263403e86a305e6048408d897b017a479449c898081e703540248081010603cc08188e71f16240c8bf878d20ea05468ee88ea8207035407980490692020408181cf03b2240c08b816d11f2157ca2f88fc820703cc06a80810fa623aa079c36101aa012403f808301e6040c0a881cf03b223240ba87930f7e065401c80670bee09d413e4175809214cc1b080d50112020403f81a902260d240bd817506d61d648b08cf282a30d84040807f034e1e543f3955082070d84040807f0206069c3ca87e7214d040e081820b058603cc024808303b2054416d876500050b6e024810304eb082c0844151925e04263a1853302a1040e161836100fe020c7ad827481e70d8403f808302060b1c07981948207040c1058cd10091040e1b0804900fe020c0818039058609d43e087951f16375a081c04906c201fc04195b92416068c08186670b8a514c2f0410380fe020c46782c304ea03ce3df87e506ed00561a480151ff1035617380d5020603cc01d89e5011226340248081010a020c296800323ba0424a2f87d7091a1b4c36d89cb0f9e428c38488ed0ace13e46a8892e81e7022425682fe81ab040c02480890102))))) (q (q (q (ReplayFast.packedGroup 6 0xd740298b8b06c22d8c4af82710e5e1bd408e9545281e15bc10582111f3a4f242e18b8d04eb19bc06a94ed0ca5014e1b08271085e08641ae8b6300a62e3a138c36306ba2b02006c3392a8a15bc32e8299001a174c05e80ff0699003600f865d0532093c1b28367001a1d248cc82dd0906441c0d79304801b1974127940f042209c4a6d83391a460d9410c89a32a8a0034590864520064844a59815d1a5109c632e8299281e08442b780370432268c447858529da31fa127c299281e084419c95450ade0a7c12782711a920cbc1c880ff05aa16da138ccdd0179093eaa2856f281e174c38780d5142619640a592111dc506ce19c829f055e0d9c1b684832a910336186811d005a363c24e402d805a0c3408e86fb0dda1c641b6889b10f6221c43f87cb0fd2033414e845f06c255440d980db049e0f14341424f8fba20ec11d827d00c60c3a016c30d005a093c15c82710cd61d1c1b686770d6909c6186811d1dde00e47368b9a849f0c3408e86fb0e32221c3f480cd9b1e0dda016c11d0df61c6444387e922ea1bec38c88870fd221ec3e5888310b20db4340889b13ee0d84aa8837703a200b43c28a9504563f4c18786d905e24b3c301404b9142335c025845f0d0606cc41d80cc847f1bbc3788aa100fa29fa11ad5712b79084e4f88f4483db09bc6b640318cf22d5a010c07d179a1bbc538802115b6083415a804904622f4c8d68154804301f45e6802117923ba433286ef00f62eec70188ed166100864cf80210a4e2b6a010c07d179a19944cf852303da00c40108ee914e2083415a809317a607a41dc80bd0cd612ac0aa85c523d2178c42884230f86372c32c4203a52a1fa413b41f381c2000a0dec6ef0363199c9f341958052140c5dd41718cc22e6a0b2d281036104b6109821913da17cc2e78f5881630d240c640a39c463a42043c0b11812028c2178155150a086433a808704f608fc1a48e39032a093c0b8840d191102c633280b1181e021c5db86ef02ca04b45c1887f06b221d20b2cb43014602c460786730dde059427f8bfd12622e0a0b2c087176e1bbc7af8c02825b4234099815481632a140438bb70cbe1bbc0708b8281472bc40438bb7150a50143f08af1010e2edc05880a3181102c60438bb715e20d7c0588067181e0b1c331812d05ca021c5db8349189e3e92096c12d02a902c657880b102aa1bd40f98a85010e2edc4e28b82825b08b410586f5010e01b45db40b195e22a140438bb71806076485387e101f62f643788d60810f0b040aa808718122e0c33294dc810f021c6018067181e0554376842f045a2a14578820b1e7d021e18c8087181205543768bd90a1210bc578871d10fe2e0c1ad80b0810f0554043820317b1021e476811c8087010401e8bb1085e00a65d58029175e00f45d8908d10fa47c45af403d808200f4043404180822b340de8bad010e00a45d782e5287a0cf431d8ed2808309c45d58029175e2b3433181bd175a021c18689771762423443e888310f621243d7875f103e298ca1e8713041a4a6c34f86f50cfe19f433b8f9d2156094c2e186d70b8e172411080d90082010c11a95c30f461e945d2827502ca15ec09684d684e3021c0de82e7175906f60148baf0cf209c45d58087037a2ec40c58acd00522ebc53187131daa219a0ded08d11061d7c0148baf037a2b343898a62837b06f4138c029175e1bf433c921b26d6298a043c029175e09c417f8bb1010e19dc33c8bad0b9a4f040fad571062d021e17f8bb104e203745d280870e8607d2043c2ff176200a45928a63175e021ca3a93471759021e04382ff176209c406e8ba503eb00ec88b88a30ebe00a43c48bae810f0bfc5d88029175e19e404381f51759021e17f8bb104e200a45d78679175a021c30f42ff94c609c41168029175e0bfc5d6867925be086456642ff84e23d240148baf04e2298c116820b0dda3cfc566427181de2eac08e8bb081df14d41388bad0c7603ba138c029175e2c949a38a62805300a45d88271157a32549a6427180522ec417f820b04e10bfe014808f176109c613881bd885e2eaa014c029175a298c09981bc84e300a45d682ff04e2171439785e1108e1f2c183427180522eb42e28270860f2c945af949314c50bfe17f813317610bfe014862517590bae105808e837b051c592402989560b8c0148bab2826082c9f683b9176210bc56685cb0ce21bb407840299762047401482eb229500a608e863929da00a4179870f02e62b3401d897d042e43142e982a1084622cc5d281bd174d0bae5d8833b0239033e0678cb885cf0cec00d407585e6054403a42db867e2c5a01fc3390269003e007803e805b003c01642cf801e411a152c00f25c50a1600792be84fb003c4ba4279801e1dda13ac00f0ea108ee007877c82cb003c82940cd801e1dea00dc165003618d42e5870f07c2188485b890506524caa00dc6350b961c3c313931d005208ec1f085cb0c6a189c33689052362033400d88af09f906e613a81658c6a172c0dc870f0cda241486881650902527c182427584ea172c116870f07c2188485b8905065109d62e5822d0c6a1c3c313931d0052002c13a82791e420fc486842798a021084336890523620f2c0b288b309f909d61f790d084c30bcc10e82150bce2414311425dab7a0552127c2e524c6558c12086131c7109061048dd90422) (ReplayFast.packedGroup 6 0x9348b487e102ea266c0a38bf282eb2e740b98c2b22d21f7c7c687e30f9e1f843ea8aa1094231fc0c28f7d04aa46940aa9395292605d20c2c6d505de05d639f8b590ace23ea0b9cde100b605b68528aa10592271461b8de11619016e61b8359143a1f843ef87e90faa3e3496181550ba605b42168c7f00ba2fcc24d895116b21c3c38d89f521820bb460683510dfe05f402d873e82db456c60686ff0e7e1cf42b3867721b2096c02e8bf2822b287412281150e024e5426d8b58822b0024122807b17e612440bf81150ace517208ac009048a2f3403d8bf3022a0dcc0e78aa117fe4f3c0cc8c36822b05fc5508d0b06b2044c08a892316b21c0417794d312961f4c3eb87d50aee1f3c3f088f306260a941bb4147832e23b45ac4139979a2a84a0287df1f1a1f843ea87e9179a0d7c2cc866900ba21745f986cb0d9e1cfc8548567126a0272082c211211502c67828f010a7237d203bc0871506253c53940659b6203cc0328bb900ee01945dc80f301620b8c04340b194ca08ac2fd830d020a03ca03bc133164d019603b8bb500ca2ecc53280f30e861bbca3a852f010e403433c8b271d26215c1e2406588f201dc5da865f0d261bbc0798983127e04e4935808700ca350203bc0f30162086c10c93b9028e2b3c1728d4100ed051e07980b11772299410582191e7e2b3a079cbbb211a21fc0798277159d03ce846887d028e2ee42178bb501e629920a3c42f176a197c0a340f381e605b45dd40f38cca03cc567867310921bbc3a082e3010e18b42ff83b9008604cc0f4929f164e36c45d98475001105b6332814785d6051a079c849266603cc043414781e64f2404340f381e62ee48f88b6081e70b8c5dd898302e6047456780ef911e2682071c93d1259028e179856f281e0ce487593c481330cfc05f839080a719b42e6805280ff033437a8b2d06c2463a030c5830306028a02cc66d030e08d2029c29501c6098c90740498c0a331a01ec6770cf20972004c0090582002407d803d001201fc02480990dde51d402c805314ce28ec54586671ebd014e029805900fe00240249475007a026437780ef15a2512c1718061139903be0de8adf15ee0764666820315d63f8c57e409981322d22024c059007a014c0778049151a2be45df8bdf05861bc43e28fa480930164079814717820124568414781e603bc02c8053037a2b7c4a78afa81e71bbc02c800900a6299c51d81850cce1d043218f5f1f4a2a2c15c84851c6503be07d800880ff0164004803d040a03ec3858cd12862015ca808db3043d0166004803d00a60164546807f169202640a38c1a813317ec155863b02ea2efc8ba90491caa1f7c5fd85671f1a14749db8f9880ff2a344d18133177e3074164807f0bf651840ba85011e1d01fe0998c1d0cc22a344d18bbf0592306c351867900fe374434d40598012014c04c816d01de03cc4d18cd10d46082c0fa86ef04f601646f28bc081e703bc0b680990dde014c079865f04f65474138427b8cbe1bbc5458a8f08f224fa138c09902da03bc07980530a52214c00482c116523ab45e040f38012014c01c8c1718422d2c193822b0fd203cc8ba8bc281df00243a180ef0ac60b2a077c0090a5e1d0c80680a902da0264377805303ea061432f951d01de253c5e041f59842253c5f141858dde00e47338a8e82db0024321816d06922e120b6c0090e8246ac07d856481330024171800928ea1bbc0298665064e21743f48869013205b48ba8a8a82db0024377947500a6199442e886901320c9c3f4816d1d0e305a0b6c00922ea0266a3a82ab13122ef45e1878900cb19dcadf85d3055a07d2004c03d0012014c60f8065178a199418c8be507760d1404c41658e960592032c009007a307c3778065183219947af4065801200f460f86ef00a614c43328065184a05b42b18be5129e12ac0aa416da3762e3c0e780e680cb1bbc54980e1171d01860b68184807b01843ff80611a8a0d2401e8061001221cc612403d80c200240298f490cc200f406e8be502aa1bc4836403d8cc20194030821900122f9413d8641084a00f2032c0611e92351400480530de2217443480650c822a4c0aa86790d360b24138406584324caa030c00900a609f40308aff1526309403e82c517ca1bc45b581550c6a2734105932a80c309f4160806518fa0182032c28900a60a7c5688a67007a1bc45b5806517810a7e0b680530cc20a2406e893b04f729d403f8bd516664124962803b28ea2f82030c2e515fa00e45e1806104f64f9c1b58c5084fb0024058807d17ca1bc40338aff1ac21f842b28a930ce22e3c4e2919917890026004829e809f0ee40784009809e014c00486f5291209ee3348afc8013013c3e2808f043a49ec10a8d110012013c13d87c4809f09f4027429f80a64d32027c053269a10bc5c582af211a221c3f4887b1f1a0a7c0068bbf29ae405402781cf0ace4f3c60e42af885e014c08e8b4917162a347368c1b06da24949b0934d04aa197433b95bc853f10bc14f811d16922e2c5468c1505de39b4a5a8c1b17f601ec1f38bdf0a12468491e856702524cd214fc42f0dda423443e88870fd209f45c58c152a8245a40068bbe84fb014c4ab427b885e019c846888710fe1fa413b8ad122ea2bda13bc6ed020d09c61a28bc480a70d841ae8a5716c6014c5c789a301e60aac7a68b1880a7)) (q (ReplayFast.packedGroup 6 0x3b418c8aa880db03b46c9934c805b03b46ca8d9106c600b4577406b8a62336473c808f00de0ae4a1a404f83b60254180808e808313ac26d9500805b15b44bc819d2c05004e009802d085e3694020404784d2163a020c42f269a49ec117837a802700b4009859901da0c64088807b00d500b6076802d1b4a0d742178a5a805b004c076802d14b62954217850911ee19a4519402d802603b401680390082142402386f50e3a23dc43e887b110e1f547c687e922d229ac2fb800d0292292a023c02d0072010400985090e3a21ec7c686f5045a10bc012c63f042a53540128fdd041d010607686ed14f219c4116842f0c7e082c51b85cd009e4342016c0ed0d2600b453c842f02e500b600985090cc223da009c0ed01f204740098a6b005a292a009c0f9023a05b40338039097219b42178041146a3bbc023805911960ee400940418dea019c01c84b9045a082c2178663211a01b443e804119d6565a08ec0f9003e04d4116842f043a08544828d11007205d451e8663023a4d320bac01f1a220d14103413581f203b437688d1152a292c3a580c11cf2079c298812b05520ae410589bf139a002451f82dd164224c452d40f981da0cec09a83192a8a044c07c88d114f22c5c3b08a8281f304d4aa28113281e0c64846887d102e0cec2178215037236f40ba80f9150105d603381d2826b0cec076813514d629a40dc806714da3bbc01c413581da05d454a81790072121409a8a5a82f30d844944175885e33ac0b6806702e70dec9a6416d885e423443f86ed020e28f209ac74706b204d432e934c828f0874116411d86b6000a076c0ed0239034e337828f01a60a4a08fd1eb023d03b6476811d211a21f44248817028e03b20b0cdb91eed051e4e4826a81db1994846887d0dda217404780ed0422085c332908d10fa212410585e10b8647a45be83332a8a57ec13a414583b2470a09ccd69001104de6de8145112904d684688870fd242949f0836c82534b6c55f40ed8a9a064a05dc66b0c160a5204ec5550011024658280ed00d101e633284c680d72a54a5a8a8280b71bb4078813680271bb4903804706fe004c2178775146d011e2178a4080271bb4903842f1471002e009814506760e0428f808f001605e200ac33b070213ac2a395f30566408a009c0150026079c19d854700d657cc1594013813a024400a813503ba147c0948381070607740488047002a0514264832100b605846cb8ecf0c12185c308893909ee3c240098f231f5237f414e845d12b63c5a02dc23906420514388805b017657141f58465050601e420c8daf02ed04a609c8145282e1f44a5391c9004e04a4237805a82730d948d14135802a234ca4b85468253009cb438f20813b0cec00a4091802a01ae1c08dbd19aa151c11b9496808f00540a287110a2a46bc24c81c100d6511200ac1cf002a079c08e807e802b005403d83190221005604e8115068a047402380150106015200ac11d008e27f40e7851f013a04540f18345002a077438683e70122385c01384f709e6370c845824107b643aa048c12924be000a023c1cf0a3e027408a81e3068a00540ee811d012226cc023813507ce04e4094925f16e904e6386834509e613ec02d84f7035238346e1413594f201541158bee808f1bec02340918df61424023c717110a210c2d4808f221634b421a843d1e223c0c1d39614802b04746f68933166e2d3452586f512c21c5c00a85670ae215ac43e88850012205c42184a10b524efc5aa8055044a08a4047910b1a5a024423d843d008d045608e80cd1659027608e81cf06ea03346f68e5b1639016e280927107ce31aa01fc05b179a2874550803f001202741a28b1716b201141f381c301c7147c1a2874b03ce03046828394813b016c5e6809d16b255140898339007e382c6068009173a287418c8bf313aa05fc6ff95ef0b1a51cc41680c11cf244bc40c836506ce0e346788f33087a37ea04ec03f1c16002402d8bcd173a0c644a58bf2807f016c5e6809d181a00fc5ac8345173a0d74550805b179a01140718c2b210a017c44f8c37063204d45f992012b2d038e02d8bcd143a1d2c2af8531071d00fe02d8bcd143a551419c940f007e038c3a5855f1c3a2ce41b2836703d9038e02d8bcd2a8a044ca078339181a2e74615805f186e1d2459d8b3906ce038c68f403f80b62f34a07820b2a8a044c19c8c0d173a0d7450e8115027230ac2b6805f18ae30dc3a4803f03562c3209cc56f281e55142af959d14461e1c10881d2822b016c5e6940f06720bcc50e811512fe157c2c181390cde55a209cc70f06620d940f6411580b62f34a0783392a8a30345ce8c2b00be30dc3a48b3b16720f9487e409d80b62f3450e809d05b62d6204ecaa100b62f3404e8345008902765ce82ef0942147c9df8e710f8d0116186804502a9016e1ba81151856016c58681391739016e02d8115013a0dd46158e5516b20cec1268a1d1246268410488ed022600d45f9929d181a23846de411586ea016c0a381151739051e586805b15422e7412289c519f61f845ff92012a81016e1ba8b9d00b630340a38c2b049a18720a3c17302da2a8458687e105863fb42b3814709362fcc900899a828f05b43f087d50fd20d84215817d21521b3c900873080b72e740a38b0d02ea30ac0b6842900b505d61ba8138828f0dd45ce81731856) (q (ReplayFast.packedGroup 6 0x5404491811b0aca287c2c6811316de3c944e9842305be374a017c0070676007400382f3005e186c91c8c9e805f00740039011011e0844179805b085e19ac005801301da1c5401b802f00661764a1984a7085a2084168821304be0a04023832f201e4e242ae4047829a1b0a01bc0072022044c047821100b610bc00580ed0e2a011c1a680ff006e54044e94047800e002c94289a0803b00740238111011e01ac0034047803a19ac04780070ade011c035c90500a708540168840808f023c003908d10fe21f400580ed0dda364c646885d0cee54043f88f85010900b6019819114490076335808f000e019c512860b02620a5437286df0bb6444c00e8840804b01c41a681c906dd005ea0795450e922862003c007068a004c00586f5005a08b42178007002e4eec43d8f8d004a051c10a89050632220c3af8cff000208ac1668175173e0d8c6778815156100c606c82ce802f001c016822d120a068c00b86ed211a21fc0834017805a10bc0058b0f0cc253745634007805a10bc00586f5000e34bc00b803127c62b5a018c06b002f001c016822d041610bc2e6866d0016004c376801700ce473c07283b901e22ad46978ad71606379c5724017802e2c3c1648ad6802f0b0c1628bce800f00b4116820b001633fc10a8147085e17344828013277621f444188870f5e1fa4018801704560944023800715ce014ca0594051f062b64acb4053805a10bc0188905045a002c67f8013002e08ac00085cd277621f444387e90416220c3d78251000e01bc180887b0f963e3402985312b4e554418781cf0215014e9dd88870fd221ec7c6800b2b4e45d40484007828e08b410a804701ae000418082b9085e1c5403391cf032218fc12b80f71a2e356400385490ed21dfc08c81a12b2e059c0cd82731d5e5544b0e401780620ae4009800b005a33fc1168215028e10bc2e689050dea36dc0298067239e039431f83b90786095c2a290970cd22ac4556877502ce14245578017019d014e029940b05862cba029cab705922aaa018c0132776221c3f488830ebe00b4116820b085e4d2c6db803100a601ac55b8aab0cf24dd434e8341252901ae016822d04161bb44e640539b6e004c9dd88870fd2014ca058b2f278e2d42029cdb7156e2aac1248ab0806300b42178013045a082c9a58db72776221c3f486f500ce425c3348aab278e2ac2016c0ed00a600b4066811500fe226c1b68031039e07642b393cf169900b60168053277621ec7c6806b00da19bc047821704220db433b801f12a902568b58b9a80db47d4004406b805a19bc14c801300a64eec44187af001603b41a280550482020c03583df01c5014e016800b01da2d5450880cd00a6309c0478217003e030473c889d017a0f5a029c0ed00162d5406683190b3203b40058b55005a1bd438a956d0e3a21f443d88850faa1f2c42180ed0016099c0298b9906ba0db417793610b46121a029c00b01da52341ae8b98805b00b4076800b00261bb4846887d00a608ac6b08b0880a7004c564800b020500b637a80ed156619a4143400b80a600b4255800b00d9021607686ed020e2bba016c00b00a600b4150806d961601b2016c08f0016014c0428b0b005a02549a6402d801603b4029871504261c7443e8817011e0214585802d11ed02160d2811080c3174c29e400b80a601840c080850016226c337897f01da48bc337897f016e15b40018f0729b902de0768b810cc25372005c061010a04ac00585d30e1a12840fd80752b8619dca558d5c810b002c2e980b700ea021438683e71f25021607680530016354c0048061030219bc2e98085019215d438c937310fa19dc4158160819303b43768c0b17021984498408581da014c005806103021bb458e8b4104ca35ea03ac5d32ae208f4347891080c353b4029800b00c21c3403a84ab019a03b425b40758016004c02980ed0dda033408a8b1d16ae198407040618ba6002c488957100a603b400986270c5e18e41f38d530e32221c3f480ed019a04546c7901b16ad002e179806100a60214088808500a6018403a8b0b001603b418c8d9313e223da042c06100ea002c0e9805300ea0184695407580c218e4510406180c257ec337800b0ba61c3c37580750a02021406482fb22ce268419d84eb11fe05bc0a08611210501d6afd866f0016174c38786eb211a21ec7c6887d102e014c0768075010a002406491670cee03d48a5830905fa4ff45eb40f58ba61c3c375866f010a1e3c1408053200657ec03a8f5300c237040768d8f11ee0cec2988f03088234b2064c5d30e1e1bac0a888ac80c319bc00585d30e1e1bac246908d00a60184042c5d30e1e1bac25495fb02a2016c3c3406190f63e3443e882b01da002450f853b0846459c33b92a480b7085c047400b80a6002a02ccf21081652ca029c66d045a10bc07588cb00a6051c482866d01d608b410a8037098610bc31a899305ce0164158911b0d1e1a3404d85d31166232c1dc820b2a5e04d4042806100b6007c01b854506d60c04a88815b1e750186482866d01d600dc2af897f00c20b9407a80c8810b04040c1854b060a032439c808501ea1c5400f874c80b3051c482866d01d608b410a803705ce01644658635026a4f0431483f5003e08b410a842f00260b947ee8eaa826b18c434282e703bd047600f848081f336140fb837e812b) (ReplayFast.packedGroup 6 0x264349815b0066039cada916902ce07540e882bb00ce00fc1dd82f90466113489f823a814b04b4098810b24f6019c2e68669004601b4097802f02be1d24052896b0c7e055419280a7009e19dc177822b1141057e036808f0b9a02140bc81fb033e063ca68804e825f019c0478203003e06444b5412d840e198432e872f02be04ac10981df03ba078c1b580370e02173401c8219025a034c097840d04aa4d843b287d70f9e083c8e541e383c604aa109c7550255083e123824b1915081e332820590e600fa101c08502f218720fdc09500da15fc04741f584324e94275803683db048c01f41e98aea021a0f3c3e707a9078e10c84ea832b0d140034165821600fc2e28bff10ee21343068164829f053c43b884d0bfe059600980510129053e2e2816506c6025209fc749072901ee03e81250932144c03d927111da053c09f8639032901ee07d807b03c60c6408c41e381f600fc0aa85c500f6042c47784990772555209fc125027e144c07d91c50772437c03d813111da0c6408c8e2d03af00fc73e8154832b144c8e283c911da12641f387eb24e104fe28991b5032a03ec24c91c50792437c93788ed07e619149bf8e170e1a341c09f81af018e26f40eb41df8cc203320eec66100d5070e01d84790019066633b8679084605f20cbc18f0012065c0cc86b2806b03042e6866d1a121d2c39c819309b2041c060866d006a173472e94f71cf1041e3aa80c1863200fc09580c1020e1d2c0e181db83260b2a0e1c1550b8a06d40b281552a6a00320b2c4911d85041e01c86ef02aa051c83640c182aa00fc2e286ef0182008c083860d0632004a083c84b020d030601f815501820594106867901210306322812b007e055406086fd0386076c3cf804e83b705542e2874b28a2215442c88571092228c435834f0c1a1a6439d86150129070e2e28091006e0a3499940c181820ce41b28f2908ce447455f416582aa00fc09591e9108e1f2c32286770cf203d40b281bd806e06e6a49806a82cb503c060856f2ad20ce410f930d191a0d941b384330bb6196c39b826f08d255ac28b81648127024c03641b5822655142988e7901820d148c381c92229002e0058195098106ce21190c502a906be29b8592831314dc0c441ab8a6e4082004c557001106a62ac80088347156c004419d8aba00220cdc551001106662c48008832f162c00441958ac200220c9c55f0011063e2508008830f1994136410585ea04120c2c66f0531060e4bf800883033d2401f417da2ce05520bcc1d9010900a601d8f5f005102d6332803e808b0b743a48045016a097c0bc817d037e46220bec045016a097c0bc81dd072d05e693b886c816b0b74022867318e50116661927705ba1d2433984890d8a02d40d74007800e011201fc007007d05d6003823e807b001c01e4021800e00820b9c0071aed05c60038f4082df001c0ca416d800e3c720b3c0070521028600380a0824f001c0934155800e05520b0c00710bd057e0038d0e82b7001c7b04149800e36ea0a3c007162905160038c008283001c7744135800e3932098c0071e6d04ae0038c7e8253001c3824119800e395a08ac0071901044600387a68217001c9004103800e243a080c007141903fe00389e281ef001c4e140f5800e28ba076c00717b903a60038c1281cb001c5a340e3800e2e1a06cc007180d035e0038b6c819f001c5e440cd800e2f4a064c007166102de0038b3c8137001c54d4099800e237a04ac00715d102460038b12811f001c5834085800e2b6a03fc007122901c60038c3080df001c5a9406d800e2b2a035c0071745016e0038b2280b3001c5bd404f800e2ae201bc00716b900ce0038a60805f001c57a4025800e2a22011c007148900760038a70802b001c5284013800e29fa006c00717f1002e24d8008800f001c19d800d0016001c00e866d0b9a10bc04782151a9200540118e5d004a28ac04d908d110e1fa4197801322c24d3456c815f247e535a009c00700160074006866d0b9a3524217808f042a00540118e5d004a0cbc00082e50026053405640258186467466d4023867255143a58e5d06ca2ce200ac00b000e0074006866d0b9a3524482808f042a10bc00a95451cba02cc06394f70131005600a908d10fa1bb442e801d001a10bc00a8023211a220c3af800b002634bc33c940b01d21e240488ad280473e0c9a64015803a00344828007011e1734192842f211a2214421887f0dda2b6433080150cd205145824015820e2bca006c01d002a004c003800d01da044402d866f1bd61c543a68739011e084400586450046158419d95011246046c4208213031e25541ee8d492ac60162011c8ed0ac90056006801d00161c5432280ed000e423444387e910fa1bb46c7885d0cba2c2c0b8808b009e005419d85311e42356c4eb90a50d2a0db2006c0ed211a21fc376800d0cba19bc011400d81da0074846887f0dda003458580239b2621d2006c01d0116001c005800d049e0d9c1b2802304de04a2011c0ed211a220c3af887d0dda21741ae8003012a2e6200ec0070cd6007401182990365008e003833b003a00bc0058485011e19ac3a382d30422001c179805b004a4a1472c90111bc2121433585310236008c35c82810cad008e0da8022805f023c00e800700b610bc335908d10fa20ac00580ed0e2a00bc004833b11da)))) (q (q (ReplayFast.packedGroup 6 0x11e00280a519d10116002801d005a00d48458037020a1b8c33b81850cde01d40068089098900de44f9380806b00747a4803f0776029448b85de805b0074002869302aa041c014803f032a00ae002806f011a02da014c7550039005e0028693003a1bc43668bff002608647a48029281e055401d80b70cf2334a006c6770cf205f2003c00500be03b2002c00d006a012c00280170616044c00380130136289c0124007803a0114a078019060634fc01f82ed000a51e4003802b0989001e0528155000e02dc072804f02922422015c6390d49005e0068035009600740228017003200b40158215043a1512015c00d006a012c002801d008a02945ff802b0046026c01289dd06b600ca015c00d006a012c00e8749002e00ac0028045006e013c094800708ee21c201bc01d0e92005c6c48001007e001401b8155024e001c99991a901c900de0d2801c8057007402280170e9200140b889df000e18e40fc91a4802f001400e8749008a5514089802b005a00dc0b989df1352382401f9569002e0b841b180bf07ca014201bc005003a5514089802b008a014c01d808f0136036401b848f007e55a400b80470969014e002801d008a0294029809501da00dc5ff89dd06b60162023c81b06ce2134999815501460f9416c804680a70074aa281130416001402280a5144e00bc01b803f01c60d6c1dd84ae806f007402280052a8a044c029802b81ee040451380fe800b007400f851f006e18fc002802b2bb900de00e851f008a07ac00c8037239a422c26283df004e050c0a5813e806f007402281eb022a00fc052820b00ba00dc0aa85c51cc1017600e80450e920c1470482e11fd207f4090930d022607ac00c811517fe147c0528067018603146708d05038a0f9c0aa86fd00d6065c39b805d0ca901ae5ff803f003a0114052814e80cf00740228749060a38241708fe903fa048498681ba8097003400e80450a0a0074006804500ce503c512856f261a55147f481fd017500de31c81e6801b00341ae806a806b0d1400e40299e92041a006c00d0de203d400e80a511262074014866f009601c401a8037007e04d466381d701d201062b78040806f00d4014801d0432503a01ac0390052003437880a50e621d8c01b80351e9206e40aa4035806e00d40748701001a1bc40528029007e04d40eb806100bb19dc92b404b801a00740da810703063d2424881ec806b00a400686f1014a224c40e801d091e00d403881b5020e048c0c040358de2380a014c091001a1bc405287310ec6007401c804b00ba055401a820b005100d600e800d0de20294048804b00ba055401c87310ec600a400e800d0de20294048804b00ba055433685cd0072217444f87310ec60854078823100d639741dc82552926031c86893c1006e00d4130867700e2445c074405d8cda03d48e888cb042a0472025c039001a1bc40528877109a00fc09a88888053503c0de401d80520074052800d019a0d84025806b13361f8444f86f110ee213439887db0cde33dc0fa860d007d012e0528029003a003406683610de200e40a28fa4803b029400e804300260b2402c804b01c2429433b86cf17fe1f8409d93c0803b1bc401480a500ba050406b873110ba1f6c44f801d010a082c03f8092810b050406b80a500520074378885d113e0214049d2c302a9021637880a50e621f6c43a884b00fe086403c803e80ff174c01480d304aa4d8427580c8803b1bc400e808502222dac0aa807f04160834485803e80ff1bc413f405d86c21bc401480a513361cc43e687e1113e1f6c02e83610e621f6c80d8fa500660444961866f02aa13ac67b833b0036082c730803e80bb406c9038033002a4b0c38082968097010c1b080a500b2004c164810d01c10106179811f02a2264a014c04b10e600fc5ff802900b2035c0a083bb014a224c40e8877100e213442e889f0fc2016431681550082026402d40418ce645d47d295512702000c15c86770e8e01fc362950908ee1122014c04b10e62ffc02e8093028202946bd809f01ee00a402080ec813f224c40e8873007e12444e481228127012c439805d02822ffc052803f012624c405b409390ee2134446907502fe0d4436c860c80bb012c4398bff014a01fc014804b040a012c378807f014a0eec049835923b2017442e884d0fb6227c3168155234a095404c8f7f00de421415080e4813357ec077409387761774025807f019e024c04c81550282253a04cd0c5234a0a84387863900ca05bc2698d32812700741dd80a5019201240798f3d0542055203fc74703264aca028c05102a9012e04c8119013e00fc5ff80a7009602141dd8051036608ca025c0a50232027c5ff8877109a224c40e885d0fc2026401f80a701260eec316815500f23d7c047804b005e02ac2808639090a209a025c03f077618b40aa810300fe1a4c03694d7214a075415e824709b6183402786d10db2012a049c7310f8621743f089c501261b72053c0950362010a04fc11901320294033809f012a010c0b6803b0586039c0ec8a03040241046218389187d027e04c80a50216019c08c86f10e621f6c42e87cd014e18fc06480cf013e0cec01580f28217019c08c86f110ba1f84073806d22d2023a073c85d0fc2271485381d90005029e08c80d729264d848d681548133004c37880a5003a008c1af805d0fd2) (ReplayFast.packedGroup 6 0xae00e8efd2212391a014c53500050096001801d0bf6090c0008009086643c432180231d4e14d40018001015202bc2ce8371037e38fc2fe8e48803b000c00e82c106d5008600080af21e213346ba401d8006005400488d31c7a007406180b3031a14d470c8ef9004a00840bd8d1d0242025c6aa4025803a030c00480171df6167401184cd0996363477983692af255ac0ce4023810e2cfc60293471501008600185351df203ec004870928aa063c2008413081a13ec6728ef1029a00ec2588d5e803b008c061801b018e00240d78efb003e005400e88d3031238f40108df28047007c02a40218006002400385211df21674087401f9c32000a003c007045607a200ec003003a3fc406180c7001206bc1b58efb0006148477c8c55124e1d04a2a80091fe202cc05c88d31c7a16740ac8b511656481c16492c515623b1c5a78209048220f415383e928c9007606180c7001206bc0d38efb00370dac00ac2c1000500364d18002801731f4001400980062e140048413081a006c7788ef7226210f469340098006006c00a818d001a002c3d58707265a1b7c0048001015a0a2cab194f48013000c0c68b850c82007400487ab0e0e03ec08b8d6516420082004c0030f561c1c08b956b0dc214cc07d800d00161d0c0c98163003e28943d082d700ae455c00485b32909007e001874303b500760018b850c821eac38386e10a6603ec00681170e86007401181632316009400f81a3013a0da42d981cd02ed00965078002803f359400f4023800600740c68b850c821eac08b8b210006064c07d8d650e0e0086507801fa71e01da00ec003003600540c6800d00161eac383932d0dc614cc08b874300023bd40568da705164d6c39c830522ae16b4a51819280370054006836a80330004a7080191d92329200cc019049632b40b08ca680333b2c0b08ed0802b0adc001401382c23bea006cf8b0005002e0848002800f15d42b58a80800b03ec001c00300fa02d40068007007e1bbc002800300f6050439887e900264e3c83080e3039e11f40028003004201ec8b480d90a5604949c7800a8027001c00281410256003401f86ef000601ec9c780e901c60384012400d80060494295800a800f00140108002800b0c64001c01d00060014349800d0672001c00d81550cf2004c378817518b6316404a963f22660b146274013800a003400e8339000e006c0aa86790dfa000c08a80a524ad001e00e8003001a503c1058115007e02945ff8875109601e4003400d8006001400c8bff001a013c00a80a11e7d0036002800d0006045400c803f0a5241d40f8889f0f9a00ac0aa870105de4e049b0867704aa174c32d842300260c4411080070052003438080050006045401f81f10f9a0bbc1888223014a2ffc92d831301fa0c5444f9001036e4e0433e867f10ea2064425860d0b8e007c01781ef0155007e0f887ad058a083494d825323a60ef4018401397fe00fc00180231c82004a00cc02b02aa007400180050d2600642fa8635005a0d1400f81d306060854194848101d60f84399831b073232bc0b5402b800a19e4015402d81f2242a015c00d000a000c37e802d268e013c05b835b0de22de2014d3c1007e0014349801d0052174c0aa80c1268e00aa016c00d00060294011801306b60342014c00d000a000c349801d278200fcae1815501820594015934706b6008a00bc0c31ff9003602c86f10006001408a803300da0ad45b58f3f007e0554105890a800f004c0018095056a0012001c01d00061d5401f4003801a000c0038015000a1a4c00b801d014a00a404d8107027224c401940298052000c0098017014a051c02340298006004c1dd800508f200740528113239a082c46181a11f8900360018013003a0094014803f001a06d4024809a801b000c009848f002e0294091881d028e224a003c00300260074a07954504160864089803f005a0094247818680070034002801d0006503c10c803f2a8a044c108820b0ade1a4c0c2866f000e00b401a81070ba6035432c82811cf100d600280a50776061c2ef848f10d21e2406c402d803a0614a078219007e082c002804120d60552006c01d00060164002869301ee005c052866f001a041c0c180411af603b2006c005003a55142b7940f042203dc337800700b21a4c05281c306ba49aa003c679001a00f40aa865101a9000e0028693014a000c05b8701005a070c01d8059268e33a40aa867700c2001a016c66f002e0074052818312620162001c003005a086401f820b014a0eec1ae8fc480070014016820b043200fc0228079109e20744238853109200d47568155000600dc663867700c2038a022c079109e20741dd801d000a1a4c0da8107030e5424247813901c500d60168219007e082c00b83bb00f2213c424880910d2016c002804b00de19bc22181990f1100b600b8005014a00b47a4803f008a02dc1dd805b0cde012c037803508f221a434c8677001a018421187bb01c9012e05b801d014a06d41ae804790ee21d4426881904d5011600e802d000a011408280470cee19bc2e9800d00ea060cb3f862f0dc6422a023c02d008a011c00e81b50e023d2401f80a50776177ca384047802e029402395c100b1011e00e8017014a19dc030866f01da01646bd8182808b1c04002802d0d26011401d81c3008e19dc030800700b1)) (q (ReplayFast.packedGroup 5 0xc003801d0012315400f82430002003c00a85350d4200440f2931b191d004654b803914da0d8454e815721cd003e0c680028003000c0c68003003e001c0108087001e0074000801501f614d477c80110a063b1c02182c917e90006001801f000e0084007801d048600040318009169e088c11382c1001230b45e382c91d8e4d9cab18da71b320ba46a382e505023bdc77f8595019638f41338eb308a61ed477d40218006003c00e801f0486000462a800700123fc406e8fe30042020c5e38c2d0cbe07ca010c0031fc61474a2a8ff1002202b4209840119ca054c0ae80271ff100469b38d4719c9003e001801f18aa001c0048a4d152e003c7f880dd0a3a3f8c5368a9d1df200e432f8cf906b22972007c0030012007c0038a97010e03ec29a8fd114f5001e001801d0bf6090c0008009000e13247f8892728aa3f8c39a800f1ff600448ed8eff1d4e0a8c1f183f307f213bc0d786b31de23bdc6c680cb08a6488c6f9819b214100462fd80c5035a071c0e581c11b4e1a446f98d8d1c7a3b1c77f8ea701fa036c14d83f904f2114c77b400f8006001c7f8836b000617ec003800f0a3a515406e807b003a090c00080091df23a9c77d83f307f23bc477b859b00760eec041400f80063f8c28e8ff10e12132400e82430002018cab1869108ce031474583e308da3bdc77c8ef51df63b1c9b784f50b36037c14d8259031e0bdc0d58df2800f000c2fd801d002200a405493d5000e1a44745847308e20132003c003005202a4008801d0bf6090c0008009004255ac00381ff08de1654a4c8eff1dea44340d68e3d05461164778800f1dfa10046514007800617ec0088029004255ac054801d000e0da497d8df31dea3bec29c819d03521b847374007802200a401085fb0046001c77c8d8d099a3bea003c003003a090c00082a32ad602a40048e8b06e20fb488681ad038a06fc1d7819d0162001c7928f131c8a100422c800f18f5001e00381a68047367479384cd1e45008600180a9003a17ec121800100123a9c97d81ff0041004600185fb002214d4001801d001202a49ea86910046119c7458473005d0046001801d0bf60024008802901524f5401592fb0046009477d8ef90b363bf41fc8ef68023000c00885350057000c00e85fb0486000400480a927aa07fc0118ea708de3bf4a4c83f919c9004600185fb00120094ab5802927aa008c008802b1e3e3c942d083f91e3100ae2ce859f1e420fe478b4011800602a400e80111dfe4424724401180064f54054801d0bf6090c000802b08020fe4008802d005f3bec84d8ef8805b000c054801d229e0dc417481ad037e4d8c6b782851905) (q (ReplayFast.packedGroup 4 0xc70c8003001e00140088001001a04cc179870b0012078439985352862015c08d800b042237ac1d88773000e408c9198ef91de63bc400b8012800f000c000870b001e0bcc005821103c20044a18811b0e6604cc0068deb0ee6015c1d88535000a001c0048335066207240a6841929f632ec00c400b8006003c000800b2862015c8758014801f452c00040058006006c0088005000e00040998015003e021c00590230a6a3be4281800f17e90056001800105e61c2c1988335039200340f090c9027a1ccca1880570029006e0018001001a04cc179870b0bf6078466887332862022c02b811b017a352419a83310392432400ac001001a467432b400b80160002008c0030002515431d950119a1003e0068043258a2fbc0408b76800f000c70c8003000e00046688211041600146678d652022015c00a813300e6003400481e10e6637ac09b81690cbe3d7c00840078006000463e8003003e0004006813305ca0054039800505e61c2c0048cd12862044c7f487290a6a54040fb8007066a052c7218e31001e0b1c15f40158006000409980730012005454a8cd1041641ac70c8a96802b000c0048001001a29a4099807303160b9451e8069189e481a008ca6d20d629aa007c04300ca140c5344007800e289c0ec8064800f076402140018036) (ReplayFast.packedGroup 0 0x30692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35314 : (runProg 6 (evenMask 217) (s35314,get4 s35314 0) p35314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h100 h102 h117 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4655,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1854 100),Z5796,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2635 u52 52),(R (R Z7360 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5158 u84 84),Z1103,Z1103⟩,⟨(R u100 Z2061 100),Z6782,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2842 63),(R (R Z7529 u28 28) u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),Z5292,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2242,(R Z6937 u31 31),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7742 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z615,Z4435,Z615,Z615⟩,⟨Z1638,(R Z5553 u93 93),Z1638,Z1638⟩,⟨Z2429,(R Z7218 u31 31),Z2429,Z2429⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z4699,Z917,Z917⟩,⟨(R u100 Z1870 100),Z5829,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2658,(R Z7414 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R Z6837 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2905,(R Z7594 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4330,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1378,(R Z5428 u93 93),Z1378,Z1378⟩,⟨(R u76 Z2278 76),(R Z6983 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3117,(R (R Z7764 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u14 Z669 14),Z4554,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1672 1),(R Z5579 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z7260 u31 31),Z2472,Z2472⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1943 38),Z6057,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u100 Z2706 100),(R Z7448 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4154 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,(R Z5227 u93 93),Z1191,Z1191⟩,⟨(R Z2185 u122 122),Z6887,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2926,(R Z7671 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z525 76),Z4358,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,Z5475,Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z7021,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3301 126),Z7804,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4583,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1740 100),Z5627,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2506,(R Z7281 u52 52),Z2506,Z2506⟩,Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5113 u84 84) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2007 71),Z6641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7480,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4182 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5270,Z1228,Z1228⟩,⟨Z2222,Z6906,Z2222,Z2222⟩,⟨(R u121 Z2956 121),Z7713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4394 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5512 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u126 Z2380 126),Z7158,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R Z7835 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z794,Z4615,Z794,Z794⟩,⟨(R u100 Z1794 100),Z5763,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2582 u52 52),Z7336,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨(R u100 Z1858 100),Z5802,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2642,Z7380,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5163 u84 84),Z1114,Z1114⟩,⟨(R u100 Z2075 100),(R Z6796 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u117 Z2855 117),Z7581,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5298,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2254,Z6941,Z2254,Z2254⟩,⟨(R u121 Z3047 121),(R Z7750 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4440,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1649,(R Z5559 u93 93),Z1649,Z1649⟩,⟨Z2438,(R Z7246 u52 52),Z2438,Z2438⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4704,Z924,Z924⟩,⟨(R u117 Z1909 117),Z5840,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2662,Z7419,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5208 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6843 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,(R Z7602 u31 31),Z2911,Z2911⟩⟩,⟨⟨Z493,Z4338,Z493,Z493⟩,⟨Z1385,Z5435,Z1385,Z1385⟩,⟨(R u100 Z2282 100),(R Z6993 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3121 u122 122),(R (R Z7768 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4562,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u65 Z1694 65),Z5610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7264 u31 31),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5095 u84 84),Z973,Z973⟩,⟨(R (R u38 Z1950 38) u46 46),Z6337,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u117 Z2748 117),(R Z7452 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4163 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,(R Z5232 u93 93),Z1200,Z1200⟩,⟨Z2189,(R Z6891 u28 28),Z2189,Z2189⟩,⟨Z2930,(R Z7689 u28 28),Z2930,Z2930⟩⟩,⟨⟨Z545,Z4364,Z545,Z545⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5482,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2326,Z7033,Z2326,Z2326⟩,⟨(R u126 Z3305 126),Z7818,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4594,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),Z5636,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2516 57),(R Z7288 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6677,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7491 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4196,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u84 84),Z5275,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2228,Z6912,Z2228,Z2228⟩,⟨(R u121 Z2963 121),(R Z7725 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4403 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1600 u93 93),(R Z5516 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2402,Z7187,Z2402,Z2402⟩,⟨Z3352,(R Z7844 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z804,Z4627,Z804,Z804⟩,⟨Z1805,Z5769,Z1805,Z1805⟩,⟨Z2596,(R Z7341 u52 52),Z2596,Z2596⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z895 90),Z4676,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u100 Z1862 100),Z5809,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2646,Z7391,Z2646,Z2646⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3875,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1126 u94 94),(R Z5169 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6807,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u127 127),(R Z7586 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R (R Z1363 u28 28) u31 31),Z5305,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2269,Z6960,Z2269,Z2269⟩,⟨(R u121 Z3060 121),(R Z7755 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4447,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1653 u94 94),(R Z5566 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2450 u127 127),(R Z7250 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5058 u84 84),Z940,Z940⟩,⟨(R u38 Z1925 38),Z5850,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2693,(R Z7434 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z320 71),(R Z4132 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z6851 u31 31),Z2151,Z2151⟩,⟨Z2916,(R Z7634 u31 31),Z2916,Z2916⟩⟩,⟨⟨(R Z514 u12 12),Z4344,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z6999 u28 28) u52 52),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z7780 u31 31) u52 52),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4567,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,(R Z7270 u52 52),Z2487,Z2487⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5100 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6497 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2764 117),(R (R Z7459 u31 31) u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4168 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z5239,Z1205,Z1205⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,⟨(R u57 Z2939 57),(R Z7694 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4382 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5491,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2336,(R Z7059 u31 31),Z2336,Z2336⟩,⟨Z3319,Z7824,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z761 14),Z4599,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z7294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3832,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,(R Z5125 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6729 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),(R Z7512 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4203,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),Z5280,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2234,(R Z6922 u28 28),Z2234,Z2234⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7733 u28 28) u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4414 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1604 u127 127),(R Z5543 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2409 63),(R Z7193 u31 31),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3359,(R Z7851 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),Z4642,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),Z5776,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2607 u122 122),Z7349,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z908 90),Z4686,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1866 100),Z5821,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2651,Z7400,Z2651,Z2651⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3879,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),(R Z5175 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z6820 u31 31),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7590 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4315 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1372,(R Z5423 u93 93),Z1372,Z1372⟩,⟨Z2274,(R Z6972 u28 28),Z2274,Z2274⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7760 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4459,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1658 u94 94),(R Z5572 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2454,(R Z7254 u28 28),Z2454,Z2454⟩,Z3469⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z958,(R Z5064 u84 84),Z958,Z958⟩,⟨(R u38 Z1934 38),Z5866,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u100 Z2698 100),(R Z7442 u52 52),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4139 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R Z6879 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2922,(R Z7657 u31 31),Z2922,Z2922⟩⟩,⟨⟨Z519,Z4348,Z519,Z519⟩,⟨(R u90 Z1421 90),Z5468,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2310,(R Z7005 u31 31),Z2310,Z2310⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7791 u31 31),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4578,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5622,Z1712,Z1712⟩,⟨Z2501,Z7277,Z2501,Z2501⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),(R (R Z5108 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),(R (R Z6561 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7467,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4178 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,Z5244,Z1217,Z1217⟩,⟨Z2216,(R Z6899 u52 52),Z2216,Z2216⟩,⟨(R u57 Z2946 57),(R Z7701 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4387 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 Z1504 62),Z5497,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2345 u125 125),(R Z7105 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,Z7829,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z774 14),Z4604,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1790 u36 36),Z5756,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7304,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3854,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1099,(R Z5151 u84 84),Z1099,Z1099⟩,⟨(R u38 Z2044 38),(R Z6755 u31 31),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2830 63),(R (R Z7522 u28 28) u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6927,Z2238,Z2238⟩,⟨(R u57 Z3021 57),(R (R Z7737 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4430,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5548 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2418 63),Z7201,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3386⟩,⟨⟨(R u65 Z843 65),Z4650,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1850 100),Z5786,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2612 u122 122),(R Z7356 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4656,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),Z5797,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2637 u52 52),Z7372,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5159 u84 84),Z1105,Z1105⟩,⟨(R u100 Z2062 100),(R Z6783 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2848 u53 53),(R Z7568 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4227,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5293,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2243,Z6938,Z2243,Z2243⟩,⟨(R u57 Z3033 57),(R Z7744 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z638,Z4436,Z638,Z638⟩,⟨Z1640,(R Z5554 u93 93),Z1640,Z1640⟩,⟨Z2431,(R Z7239 u31 31),Z2431,Z2431⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z4700,Z919,Z919⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨Z2659,Z7416,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5184 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R (R Z7595 u28 28) u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z481 76),Z4332,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,(R Z5429 u93 93),Z1379,Z1379⟩,⟨(R u100 Z2279 100),Z6985,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3118 u122 122),(R Z7765 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4556,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5584 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7261 u31 31),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5070 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6061 u28 28),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u100 Z2709 100),(R Z7449 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4156 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5228 u93 93),Z1193,Z1193⟩,⟨(R Z2186 u122 122),Z6888,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2927,Z7678,Z2927,Z2927⟩⟩,⟨⟨(R u76 Z526 76),Z4360,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),Z5476,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2321 u61 61),Z7027,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),Z7808,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4584,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1741 100),Z5629,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2507,Z7283,Z2507,Z2507⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5117 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2010 71),(R Z6645 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2787 62),Z7482,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4183 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5271,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2223,(R Z6908 u31 31),Z2223,Z2223⟩,⟨(R u121 Z2957 121),(R Z7716 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4396 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5513 u93 93),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u126 Z2386 126),(R Z7165 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,Z7836,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z801 76),Z4616,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1796 100),Z5765,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2585,Z7338,Z2585,Z2585⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,Z4667,Z864,Z864⟩,⟨(R u100 Z1859 100),Z5804,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2643,(R Z7381 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5165 u84 84),Z1115,Z1115⟩,⟨(R Z2080 u102 102),(R Z6797 u31 31),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2857,Z7583,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5300,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6942,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3048 121),(R Z7751 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4442,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1650,(R Z5560 u93 93),Z1650,Z1650⟩,⟨Z2440,Z7247,Z2440,Z2440⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4722,Z926,Z926⟩,⟨(R u117 Z1911 117),Z5841,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z7420,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z3914,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,(R Z6844 u28 28),Z2131,Z2131⟩,⟨Z2912,(R (R Z7603 u31 31) u52 52),Z2912,Z2912⟩⟩,⟨⟨Z505,Z4340,Z505,Z505⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6994 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3123 u122 122),(R Z7772 u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4563,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z7266,Z2482,Z2482⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R Z5096 u84 84),Z976,Z976⟩,⟨Z1977,(R Z6409 u28 28),Z1977,Z1977⟩,⟨(R u117 Z2757 117),(R Z7454 u31 31),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z334,(R Z4164 u84 84),Z334,Z334⟩,⟨Z1201,(R Z5233 u93 93),Z1201,Z1201⟩,⟨Z2194,(R Z6892 u31 31),Z2194,Z2194⟩,⟨(R u57 Z2933 57),(R Z7690 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4370 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),Z5485,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z7042,Z2330,Z2330⟩,⟨(R u126 Z3306 126),Z7820,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4595,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1754 100),Z5640,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),Z7289,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7497,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4199 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),Z5277,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2230,Z6914,Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7728 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4404 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5518 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),Z7189,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3353,Z7845,Z3353,Z3353⟩⟩,⟨⟨(R Z808 u78 78),Z4628,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1808,Z5771,Z1808,Z1808⟩,⟨Z2599,Z7342,Z2599,Z2599⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z4682,Z897,Z897⟩,⟨(R u100 Z1863 100),Z5814,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2647,Z7392,Z2647,Z2647⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3876,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1127 u94 94),(R Z5170 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),(R Z6808 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z7587,Z2878,Z2878⟩⟩,⟨⟨Z440,Z4247,Z440,Z440⟩,⟨(R (R Z1364 u28 28) u31 31),Z5310,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u100 Z2270 100),(R Z6961 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3069 u127 127),(R Z7756 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u14 Z655 14),Z4450,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1654 u94 94),(R Z5567 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2451 u127 127),(R Z7251 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R Z5059 u84 84) u93 93),Z942,Z942⟩,⟨(R u38 Z1927 38),Z5854,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2694,Z7436,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4134 u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u46 46),(R Z6853 u31 31),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2917,(R (R Z7643 u28 28) u31 31),Z2917,Z2917⟩⟩,⟨⟨(R Z515 u12 12),Z4345,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,Z5465,Z1390,Z1390⟩,⟨(R u76 Z2287 76),(R Z7001 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),(R Z7782 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4568,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5618,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7272,Z2489,Z2489⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5102 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z6521,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7460 u31 31),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4170 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z5240,Z1207,Z1207⟩,⟨Z2210,Z6896,Z2210,Z2210⟩,⟨(R u57 Z2940 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4383 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5492,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2339,Z7069,Z2339,Z2339⟩,⟨Z3321,(R Z7825 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z762 14),Z4600,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R Z1787 u36 36),Z5650,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7296,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3833,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1092,(R Z5148 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2023 71),Z6737,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),(R Z7513 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5282,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2235,(R Z6923 u31 31),Z2235,Z2235⟩,⟨Z3018,(R (R Z7734 u28 28) u31 31),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),(R Z4415 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),Z7197,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z4643,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1847 100),Z5777,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2608 u122 122),(R (R Z7353 u28 28) u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z4687,Z909,Z909⟩,⟨(R u100 Z1867 100),Z5823,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2655,(R Z7401 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3880,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7591 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4316 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1373,(R Z5424 u93 93),Z1373,Z1373⟩,⟨(R u76 Z2275 76),(R Z6973 u31 31),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7761 u28 28) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4462,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1659,(R Z5574 u93 93),Z1659,Z1659⟩,⟨Z2459,(R (R Z7255 u28 28) u52 52),Z2459,Z2459⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5065 u84 84),Z961,Z961⟩,⟨(R u38 Z1936 38),Z6017,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u100 Z2700 100),Z7443,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5222 u93 93),Z1184,Z1184⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨Z2923,Z7660,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z520 76),Z4350,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5470,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7006 u31 31),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7792 u31 31) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4579,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1729 38),Z5623,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2502,Z7278,Z2502,Z2502⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u53 53),(R (R Z5109 u84 84) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1995 7),(R Z6565 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7474,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4179 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5245,Z1222,Z1222⟩,⟨Z2217,Z6900,Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R Z7702 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4388 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1509 62),Z5501,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2346 u125 125),Z7121,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3328,Z7831,Z3328,Z3328⟩⟩,⟨⟨(R Z783 u12 12),Z4610,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3858,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1100,(R Z5152 u84 84),Z1100,Z1100⟩,⟨(R u38 Z2045 38),(R Z6769 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2832,(R Z7523 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z392 1),Z4220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6928,Z2239,Z2239⟩,⟨(R u57 Z3022 57),(R (R Z7738 u28 28) u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4431,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5549 u93 93),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u63 Z2420 63),Z7204,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3388⟩,⟨⟨(R u65 Z845 65),Z4651,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1851 100),Z5790,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,(R Z7357 u28 28),Z2613,Z2613⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4662,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1856 100),Z5799,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2638 u52 52),Z7376,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5160 u84 84),Z1108,Z1108⟩,⟨(R u100 Z2073 100),(R Z6784 u31 31),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u117 Z2852 117),(R Z7578 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5295,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2245,Z6939,Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z7745 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4438,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1641,(R Z5556 u93 93),Z1641,Z1641⟩,⟨Z2432,Z7240,Z2432,Z2432⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z4702,Z921,Z921⟩,⟨(R u38 Z1876 38),Z5835,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2660,Z7417,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5185 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2909,(R Z7596 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4334,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1381,Z5433,Z1381,Z1381⟩,⟨Z2280,(R Z6990 u52 52),Z2280,Z2280⟩,⟨(R Z3119 u122 122),(R (R Z7766 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4559,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u65 Z1689 65),Z5608,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7262 u31 31),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5071 u84 84),Z969,Z969⟩,⟨(R (R u38 Z1948 38) u46 46),Z6089,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2714 u84 84),(R Z7450 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4159 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5229 u93 93),Z1195,Z1195⟩,⟨(R Z2187 u122 122),Z6889,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2928,(R Z7680 u52 52),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z529 76),Z4362,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5478,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2323,Z7028,Z2323,Z2323⟩,⟨(R u126 Z3303 126),Z7811,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4590,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5630,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5118 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),Z6653,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7487,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4184 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),Z5272,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2224,Z6909,Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z7717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4399 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1584,(R Z5514 u93 93),Z1584,Z1584⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z7178 u28 28),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3341,(R Z7838 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z802 76),Z4623,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1797 100),Z5766,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2586 u52 52),Z7339,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,Z4668,Z877,Z877⟩,⟨(R u100 Z1860 100),Z5805,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2644,Z7382,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5166 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,⟨(R u117 Z2863 117),Z7584,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4243,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u36 36),Z6945,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3058 121),(R (R Z7752 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4443,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1651,(R Z5561 u93 93),Z1651,Z1651⟩,⟨(R Z2448 u127 127),(R (R Z7248 u28 28) u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4723,Z935,Z935⟩,⟨(R u117 Z1914 117),Z5844,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2664,(R Z7421 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z3923,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6845 u28 28),Z2136,Z2136⟩,⟨Z2913,Z7626,Z2913,Z2913⟩⟩,⟨⟨Z506,Z4342,Z506,Z506⟩,⟨Z1387,Z5437,Z1387,Z1387⟩,⟨(R u76 Z2284 76),(R Z6997 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3190 62),(R Z7778 u31 31),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z705,Z4564,Z705,Z705⟩,⟨(R u65 Z1698 65),Z5612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z7267,Z2484,Z2484⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z6441 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2758 117),(R Z7456 u31 31),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,Z5237,Z1202,Z1202⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨(R u57 Z2935 57),(R Z7692 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4371 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1455,Z5488,Z1455,Z1455⟩,⟨Z2332,(R Z7044 u31 31),Z2332,Z2332⟩,⟨(R Z3315 u127 127),(R Z7821 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4596,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5641,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7291,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5122 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6716,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7499 u52 52),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4200 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5278,Z1235,Z1235⟩,⟨Z2232,(R Z6915 u52 52),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7729,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4411 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2407 63),Z7191,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3355,Z7847,Z3355,Z3355⟩⟩,⟨⟨Z811,Z4631,Z811,Z811⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨Z2602,Z7346,Z2602,Z2602⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z899 90),Z4683,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1864 100),Z5817,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2648,(R Z7393 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R Z294 u78 78),Z3877,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1128 u94 94),(R Z5172 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z6814,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2882,(R (R Z7588 u28 28) u31 31),Z2882,Z2882⟩⟩,⟨⟨(R u14 Z447 14),Z4248,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1365 u28 28),(R Z5418 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2272 76),(R Z6962 u31 31),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3071,(R (R Z7757 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z657 14),Z4451,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1655 u94 94),(R Z5569 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2452 u127 127),(R Z7252 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5060 u84 84),Z943,Z943⟩,⟨(R u38 Z1928 38),Z5855,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u100 Z2695 100),Z7437,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4135 u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5217,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u46 46),(R (R Z6854 u31 31) u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2920,(R (R Z7650 u28 28) u52 52),Z2920,Z2920⟩⟩,⟨⟨(R Z517 u12 12),Z4346,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1391,Z5466,Z1391,Z1391⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7003 u31 31),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3202 126),(R Z7787 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5619,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z7275,Z2495,Z2495⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5105 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z6533 u28 28) u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7462,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4172 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨Z2212,Z6897,Z2212,Z2212⟩,⟨(R u57 Z2941 57),(R Z7696 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4384 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1472 u61 61),Z5494,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2342 u125 125),(R Z7073 u31 31),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z772 14),Z4602,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R Z1788 u36 36),Z5753,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),(R Z7298 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3839,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1097,(R Z5149 u84 84),Z1097,Z1097⟩,⟨Z2024,(R Z6746 u52 52),Z2024,Z2024⟩,⟨(R u126 Z2816 126),Z7518,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z386,Z4215,Z386,Z386⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5283,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2236,Z6925,Z2236,Z2236⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7735 u28 28) u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4416 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,(R Z5545 u93 93),Z1606,Z1606⟩,⟨(R u63 Z2413 63),Z7198,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3384⟩,⟨⟨(R u1 Z828 1),Z4644,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1848 100),Z5780,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2610 u122 122),(R Z7354 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z910 90),Z4688,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z1868 100),Z5825,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2656,Z7412,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5178 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6830 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7592 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4318,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R Z5425 u93 93),Z1375,Z1375⟩,⟨(R u100 Z2276 100),Z6975,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7762 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z664 14),Z4463,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u1 Z1663 1),(R Z5575 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z7256 u28 28),Z2461,Z2461⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5066 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1937 38),Z6029,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2703,(R (R Z7444 u28 28) u31 31),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z327 71),(R Z4151 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R Z5225 u93 93),Z1187,Z1187⟩,⟨Z2180,Z6885,Z2180,Z2180⟩,⟨Z2924,Z7668,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z522 76),Z4351,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1424 90),Z5471,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7017,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7798,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4580,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5625,Z1732,Z1732⟩,⟨Z2503,Z7279,Z2503,Z2503⟩,Z3528⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R Z1049 u53 53),(R (R Z5110 u84 84) u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),(R Z6581 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7478,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),(R Z4180 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5268,Z1223,Z1223⟩,⟨Z2220,Z6901,Z2220,Z2220⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7703 u31 31) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4391 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5506,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2347 u125 125),(R Z7126 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,(R Z7832 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z790 76),Z4612,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1792 100),Z5759,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1101,(R Z5154 u84 84),Z1101,Z1101⟩,⟨(R u38 Z2046 38),Z6779,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2833 63),(R Z7526 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1317 90),Z5289,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2240,Z6931,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z599,Z4432,Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5551 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,Z7216,Z2423,Z2423⟩,Z3390⟩,⟨⟨(R u65 Z847 65),Z4652,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1852 100),Z5791,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2632,(R Z7358 u28 28),Z2632,Z2632⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4663,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),Z5800,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2640,Z7377,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z5162 u84 84),Z1109,Z1109⟩,⟨(R u100 Z2074 100),(R Z6791 u52 52),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2854 117),(R Z7579 u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5296,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2248,Z6940,Z2248,Z2248⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4439,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1642,(R Z5557 u93 93),Z1642,Z1642⟩,⟨Z2434,Z7245,Z2434,Z2434⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4703,Z922,Z922⟩,⟨(R Z1897 u53 53),Z5838,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2661,Z7418,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5190 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,(R Z7598 u31 31),Z2910,Z2910⟩⟩,⟨⟨(R u90 Z486 90),Z4336,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R u76 Z2281 76),(R (R Z6992 u28 28) u31 31),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3120 u122 122),(R Z7767 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4560,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u65 Z1692 65),Z5609,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7263 u31 31) u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5089 u84 84),Z971,Z971⟩,⟨(R (R u38 Z1949 38) u46 46),Z6305,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u117 Z2746 117),(R (R Z7451 u28 28) u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R Z5230 u93 93),Z1197,Z1197⟩,⟨(R Z2188 u122 122),Z6890,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2929,(R (R Z7688 u28 28) u31 31),Z2929,Z2929⟩⟩,⟨⟨Z535,Z4363,Z535,Z535⟩,⟨(R u90 Z1433 90),Z5479,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2325,Z7030,Z2325,Z2325⟩,⟨(R u126 Z3304 126),Z7814,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4592,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1752 100),Z5633,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2515 57),Z7287,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5119 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6661,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),Z7490,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),Z5274,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2226,Z6911,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z7723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4400 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1585,(R Z5515 u93 93),Z1585,Z1585⟩,⟨Z2401,(R Z7179 u31 31),Z2401,Z2401⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z803 76),Z4624,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1799 100),Z5768,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2590,Z7340,Z2590,Z2590⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),Z4675,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1861 100),Z5808,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2645,Z7383,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z5167 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6804 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2864 117),Z7585,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4245,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5304,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6950 u31 31),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4446,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1652,(R Z5564 u93 93),Z1652,Z1652⟩,⟨Z2449,(R Z7249 u28 28),Z2449,Z2449⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z4724,Z938,Z938⟩,⟨(R Z1919 u102 102),Z5845,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z7422,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R Z4130 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5213,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R (R Z6846 u28 28) u52 52),Z2145,Z2145⟩,⟨Z2914,(R Z7628 u52 52),Z2914,Z2914⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨Z1388,Z5440,Z1388,Z1388⟩,⟨(R u100 Z2285 100),(R Z6998 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 Z3192 62),(R Z7779 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4566,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5614,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z7268,Z2485,Z2485⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5099 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z6493 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),(R Z7458 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4167 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5238,Z1203,Z1203⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨(R u57 Z2937 57),(R Z7693 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4372 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5489,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2334,(R Z7058 u28 28),Z2334,Z2334⟩,⟨Z3318,Z7822,Z3318,Z3318⟩⟩,⟨⟨Z758,Z4598,Z758,Z758⟩,⟨(R Z1763 u102 102),Z5644,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2541 121),(R Z7292 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1086,(R Z5124 u84 84),Z1086,Z1086⟩,⟨(R u71 Z2021 71),(R Z6722 u31 31),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7503 u31 31),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4202,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5279,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6920,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7732 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4412 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5542 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2408,(R Z7192 u28 28),Z2408,Z2408⟩,⟨Z3357,(R Z7848 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z4639,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1845 100),Z5774,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2605,Z7348,Z2605,Z2605⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),Z4684,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1865 100),Z5820,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2649,Z7398,Z2649,Z2649⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3878,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1129,(R Z5173 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6816 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,(R Z7589 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u14 Z458 14),(R Z4314 u93 93),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5421 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u100 Z2273 100),(R Z6969 u52 52),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7759 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4458,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1656 u94 94),(R Z5570 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2453 u127 127),(R Z7253 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z5063 u84 84),Z954,Z954⟩,⟨(R u38 Z1931 38),Z5860,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2697,Z7440,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z324 71),(R Z4138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5219,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u46 46),(R Z6855 u31 31),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2921,(R Z7656 u31 31),Z2921,Z2921⟩⟩,⟨⟨(R Z518 u12 12),Z4347,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,Z5467,Z1392,Z1392⟩,⟨Z2295,(R Z7004 u31 31),Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R (R Z7789 u31 31) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4571,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5620,Z1706,Z1706⟩,⟨Z2500,(R Z7276 u52 52),Z2500,Z2500⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,(R (R Z5107 u84 84) u93 93),Z1028,Z1028⟩,⟨(R u7 Z1992 7),(R Z6557 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7463,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4177 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5242,Z1212,Z1212⟩,⟨Z2215,Z6898,Z2215,Z2215⟩,⟨(R u57 Z2945 57),(R Z7698 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4386 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5496,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2344 u125 125),(R Z7097 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3324,(R Z7828 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u14 Z773 14),Z4603,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1789 u36 36),Z5755,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),Z7300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3840,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1098,(R Z5150 u84 84),Z1098,Z1098⟩,⟨Z2030,Z6753,Z2030,Z2030⟩,⟨Z2825,(R Z7520 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z387,Z4216,Z387,Z387⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5285,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2237,Z6926,Z2237,Z2237⟩,⟨(R u57 Z3020 57),(R (R Z7736 u28 28) u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4429,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5546 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2415 63),Z7199,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3385⟩,⟨⟨(R u65 Z840 65),Z4649,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1849 100),Z5781,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2611 u122 122),(R Z7355 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),Z4698,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1869 100),Z5826,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2657,(R Z7413 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5180 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6835,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7593 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4319,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1377,(R Z5426 u93 93),Z1377,Z1377⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6976,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3105,(R Z7763 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z666 14),Z4464,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u1 Z1666 1),(R Z5578 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7258 u31 31),Z2463,Z2463⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5067 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1940 38),Z6041,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u100 Z2704 100),(R Z7446 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4152 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1189,(R Z5226 u93 93),Z1189,Z1189⟩,⟨(R Z2183 u122 122),Z6886,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2925,Z7669,Z2925,Z2925⟩⟩,⟨⟨(R u76 Z523 76),Z4352,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1426 76),Z5474,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7020 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7802,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4582,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1736 u36 36),Z5626,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2505,Z7280,Z2505,Z2505⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5112 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),Z6633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2783 62),Z7479,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4181 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5269,Z1224,Z1224⟩,⟨Z2221,Z6902,Z2221,Z2221⟩,⟨(R u121 Z2955 121),(R Z7704 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4392 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 Z1515 62),(R Z5511 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),(R (R Z7128 u28 28) u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,Z7834,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z791 76),Z4614,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1793 100),Z5762,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2581 u52 52),(R Z7333 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,(R Z5155 u84 84),Z1102,Z1102⟩,⟨(R Z2055 u36 36),Z6780,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2834 63),(R Z7528 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1322 90),Z5290,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2241,Z6933,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7740 u28 28) u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u14 Z609 14),Z4434,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1637,(R Z5552 u93 93),Z1637,Z1637⟩,⟨Z2428,(R Z7217 u28 28),Z2428,Z2428⟩,Z3413⟩,⟨⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z5794,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2634 u52 52),(R Z7359 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35314 ok35314)
